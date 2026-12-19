// Stores and evaluates the shared Boolean DAG (`Predicate`) representing the
// retry backedge condition of a read-only spin loop.

mod stable_words;

use super::{Operand, Scalar, SpinCondition, Subject, scalars::Expressions};
use semantic_vocabulary::ScalarType;
use stable_words::StableWords;
use std::ops::Not;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Guard {
    node: usize, // 1-based index into `Predicate::nodes`; 0 is reserved for `NEVER`/`ALWAYS`.
    inverted: bool, // Negates the referenced node (or `NEVER` -> `ALWAYS` when `node == 0`).
}

pub(super) const NEVER: Guard = Guard {
    node: 0,
    inverted: false,
};
pub(super) const ALWAYS: Guard = Guard {
    node: 0,
    inverted: true,
};

impl Not for Guard {
    type Output = Self;
    fn not(mut self) -> Self {
        self.inverted = !self.inverted;
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Node {
    Observation(Subject, SpinCondition),
    Computed(usize),
    Both(Guard, Guard),
    Select(Guard, Guard, Guard),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super::super) struct Predicate {
    nodes: Vec<Node>, // Topologically ordered DAG; node `i` only references indices < `i`.
    pub(super) expressions: Expressions, // Flat scalar-expression steps referenced by `Node::Computed`.
    pub(super) retry: Guard, // Root guard that evaluates to true iff the loop takes a backedge.
}

impl Predicate {
    pub(super) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            expressions: Expressions::default(),
            retry: NEVER,
        }
    }

    fn push(&mut self, node: Node) -> Guard {
        self.nodes.push(node);
        Guard {
            node: self.nodes.len(),
            inverted: false,
        }
    }

    pub(super) fn computed(&mut self, index: usize) -> Guard {
        self.push(Node::Computed(index))
    }

    pub(super) fn observe(&mut self, subject: Subject, test: SpinCondition) -> Guard {
        self.push(Node::Observation(subject, test))
    }

    pub(super) fn both(&mut self, a: Guard, b: Guard) -> Guard {
        if a == NEVER || b == NEVER || a == !b {
            NEVER
        } else if a == ALWAYS || a == b {
            b
        } else if b == ALWAYS {
            a
        } else {
            self.push(Node::Both(a, b))
        }
    }

    pub(super) fn either(&mut self, a: Guard, b: Guard) -> Guard {
        !self.both(!a, !b)
    }

    /// This phi is used only on paths that reach its block. On this incoming
    /// edge it has the new value; on every previous arrival it keeps its value.
    pub(super) fn select(&mut self, guard: Guard, yes: Guard, no: Guard) -> Guard {
        let on_edge = |value: Guard, edge: Guard| {
            if value == edge {
                ALWAYS
            } else if value == !edge {
                NEVER
            } else {
                value
            }
        };
        let yes = on_edge(yes, guard);
        let no = on_edge(no, !guard);
        if guard == ALWAYS || yes == no {
            yes
        } else if guard == NEVER {
            no
        } else if yes == ALWAYS {
            self.either(guard, no)
        } else if no == ALWAYS {
            self.either(!guard, yes)
        } else if yes == NEVER {
            self.both(!guard, no)
        } else if no == NEVER {
            self.both(guard, yes)
        } else {
            self.push(Node::Select(guard, yes, no))
        }
    }

    pub(in super::super) fn subjects(&mut self) -> impl Iterator<Item = &mut Subject> {
        self.nodes
            .iter_mut()
            .filter_map(|node| match node {
                Node::Observation(subject, _) => Some(subject),
                _ => None,
            })
            .chain(self.expressions.subjects())
    }

    pub(in super::super) fn subject_refs(&self) -> impl Iterator<Item = &Subject> {
        self.nodes
            .iter()
            .filter_map(|node| match node {
                Node::Observation(subject, _) => Some(subject),
                _ => None,
            })
            .chain(self.expressions.subject_refs())
    }

    pub(in super::super) fn substitute(
        &mut self,
        map: impl Copy + Fn(Operand) -> Option<Operand>,
    ) -> Option<()> {
        for node in &mut self.nodes {
            if let Node::Observation(_, test) = node {
                test.comparison.substitute(map)?;
            }
        }
        self.expressions.substitute(map)
    }

    pub(in super::super::super) fn evaluate<K: Eq + std::hash::Hash>(
        &self,
        mut observe: impl FnMut(&Subject, SpinCondition) -> (Observation, Option<(K, SpinCondition)>),
        cell: impl Fn(&Subject, ScalarType) -> Result<Scalar, Observation>,
        formal: impl Fn(Operand) -> Option<Scalar>,
    ) -> Observation {
        // An opaque call or possible trap can prevent this iteration from
        // reaching its retry. A later comparison cannot establish completion.
        let computed = match self.expressions.evaluate(cell, formal) {
            Ok(values) => values,
            Err(unknown) => return unknown,
        };
        if self.nodes.is_empty() {
            return Observation::Known(self.retry.inverted);
        }
        let mut answers = vec![Observation::Known(false); self.nodes.len() + 1];
        let mut words = StableWords::default();
        for (index, node) in self.nodes.iter().enumerate() {
            if let Node::Computed(id) = node {
                answers[index + 1] = match computed[*id] {
                    Ok(Scalar::Boolean(value)) => Observation::Known(value),
                    Ok(_) => Observation::Unproved,
                    Err(unknown) => unknown,
                };
            } else if let Node::Observation(subject, test) = node {
                let (answer, stable_word) = observe(subject, *test);
                answers[index + 1] = answer;
                if let Some((word, known_test)) = stable_word
                    && answer == Observation::Unproved
                {
                    words.record(word, index + 1, known_test);
                }
            }
        }
        let result = self.reduce(&mut answers);
        if result == Observation::Unproved && !words.is_empty() {
            words
                .decide(&mut answers, |answers| self.reduce(answers))
                .unwrap_or(result)
        } else {
            result
        }
    }

    fn reduce(&self, answers: &mut [Observation]) -> Observation {
        let value = |answers: &[Observation], guard: Guard| {
            let answer = answers[guard.node];
            if guard.inverted { !answer } else { answer }
        };
        for (index, node) in self.nodes.iter().enumerate() {
            let answer = match node {
                Node::Observation(..) | Node::Computed(_) => continue,
                Node::Both(left, right) => value(answers, *left).and(value(answers, *right)),
                Node::Select(test, yes, no) => {
                    let yes = value(answers, *yes);
                    let no = value(answers, *no);
                    match value(answers, *test) {
                        Observation::Known(true) => yes,
                        Observation::Known(false) => no,
                        _ if yes == no => yes,
                        unknown => [unknown, yes, no]
                            .into_iter()
                            .filter(|choice| !matches!(choice, Observation::Known(_)))
                            .reduce(Observation::and)
                            .unwrap_or(Observation::Unproved),
                    }
                }
            };
            answers[index + 1] = answer;
        }
        value(answers, self.retry)
    }
}

/// Keep caller-supplied progress separate from a locally unresolved word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super::super) enum Observation {
    Known(bool),     // Exact boolean answer proved from current storage and facts.
    Unproved,        // Local storage could not exclude the blocking outcome.
    Supplied,        // Only caller-supplied storage can keep the wait blocked.
    PendingProvider, // Outcome depends on a provider not yet selected for the target.
}

impl Observation {
    pub(super) fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Known(false), _) | (_, Self::Known(false)) => Self::Known(false),
            (Self::Known(true), value) | (value, Self::Known(true)) => value,
            (Self::Unproved, _) | (_, Self::Unproved) => Self::Unproved,
            (Self::Supplied, _) | (_, Self::Supplied) => Self::Supplied,
            (Self::PendingProvider, Self::PendingProvider) => Self::PendingProvider,
        }
    }
}

impl Not for Observation {
    type Output = Self;
    fn not(self) -> Self {
        match self {
            Self::Known(value) => Self::Known(!value),
            unknown => unknown,
        }
    }
}
