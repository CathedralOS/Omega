//! Prepare semantic equalities once per fixed fact roster. A usable equality
//! fixes one source to a finite nonzero literal; consistent equalities about
//! that source all agree. Search never rescans every fact for each cast or
//! treats IEEE equality with zero as stored-value identity.

use super::super::{Fact, ProofNode, ProofRule, Proposition, Prover, ScalarTerm, node};
use proof_admission::{float_integer_conversion_substitution, float_integer_equality_subject};
use std::sync::Arc;

pub(in crate::proofs::prove) struct Equalities {
    subjects: Vec<(ScalarTerm, usize)>,
    preconditions: Vec<(Proposition, usize)>,
}
impl Equalities {
    pub(in crate::proofs::prove) fn new(facts: &[Fact]) -> Self {
        let mut subjects: Vec<(ScalarTerm, usize)> = Vec::new();
        let mut preconditions: Vec<(Proposition, usize)> = Vec::new();
        for (index, fact) in facts.iter().enumerate() {
            if let Proposition::IeeeFloatIntegerExact { source, target } = fact.proposition()
                && let Ok(carrier) = semantic_vocabulary::fixed_integer_type(*target)
                && let Ok(rows) =
                    semantic_vocabulary::float_integer_preconditions(source.clone(), carrier)
            {
                for row in rows {
                    if let Err(pos) =
                        preconditions.binary_search_by(|(existing, _)| existing.cmp(&row))
                    {
                        preconditions.insert(pos, (row, index));
                    }
                }
            }
            if let Some(subject) = float_integer_equality_subject(fact.proposition())
                && let Err(pos) = subjects.binary_search_by(|(existing, _)| existing.cmp(subject))
            {
                subjects.insert(pos, (subject.clone(), index));
            }
        }
        Self {
            subjects,
            preconditions,
        }
    }
    fn get(&self, subject: &ScalarTerm) -> Option<usize> {
        self.subjects
            .binary_search_by(|(existing, _)| existing.cmp(subject))
            .ok()
            .map(|pos| self.subjects[pos].1)
    }
    fn precondition(&self, goal: &Proposition) -> Option<usize> {
        self.preconditions
            .binary_search_by(|(existing, _)| existing.cmp(goal))
            .ok()
            .map(|pos| self.preconditions[pos].1)
    }
}

impl Prover<'_> {
    pub(in crate::proofs::prove) fn float_integer_conversion(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if let Some(index) = self.float_integer_equalities.precondition(goal) {
            return Some(node(
                goal.clone(),
                ProofRule::FloatIntegerConversion {
                    premise: Arc::new(self.facts[index].proof(&self.facts)),
                    computed: None,
                },
            ));
        }
        let candidates = match goal {
            Proposition::IeeeFloatIntegerExact { source, .. } => {
                [self.float_integer_equalities.get(source), None]
            }
            Proposition::ScalarIeeeFloatComparison { left, right, .. } => [
                self.float_integer_equalities.get(left),
                self.float_integer_equalities.get(right),
            ],
            _ => return None,
        };
        for index in candidates.into_iter().flatten() {
            let equality = self.facts[index].proposition().clone();
            let Ok(computed) = float_integer_conversion_substitution(self.context, goal, &equality)
            else {
                continue;
            };
            // Each step removes a source endpoint. An IEEE comparison has at
            // most two; exactness has one. No application expands the graph.
            let Ok(proof) = self.prove(&computed) else {
                continue;
            };
            return Some(node(
                goal.clone(),
                ProofRule::FloatIntegerConversion {
                    premise: Arc::new(self.facts[index].proof(&self.facts)),
                    computed: Some(Arc::new(proof)),
                },
            ));
        }
        None
    }
}
