// Indexed float-to-integer exactness preconditions and nonzero finite equality substitution for `FloatIntegerConversion` proofs.
//
// We index usable equalities once per fixed fact roster: each fixes one float
// source to a finite nonzero literal, so consistent equalities agree without
// rescanning facts per cast or treating IEEE equality with zero (`+0.0 == -0.0`)
// as stored-value identity.

use super::super::{Fact, ProofNode, ProofRule, Proposition, Prover, ScalarTerm, node};
use proof_admission::{float_integer_conversion_substitution, float_integer_equality_subject};
use std::sync::Arc;

pub(in crate::proofs::prove) struct Equalities {
    subjects: Vec<(ScalarTerm, usize)>, // Sorted & deduped `(subject, earliest_fact_index)` for nonzero finite equalities.
    preconditions: Vec<(Proposition, usize)>, // Sorted & deduped `(precondition, earliest_fact_index)` from `IeeeFloatIntegerExact`.
}
impl Equalities {
    pub(in crate::proofs::prove) fn new(facts: &[Fact]) -> Self {
        Self::from_propositions(
            facts
                .iter()
                .enumerate()
                .map(|(fact_index, fact)| (fact_index, fact.proposition())),
        )
    }

    fn from_propositions<'p>(propositions: impl Iterator<Item = (usize, &'p Proposition)>) -> Self {
        let mut subjects: Vec<(ScalarTerm, usize)> = Vec::new();
        let mut preconditions: Vec<(Proposition, usize)> = Vec::new();
        for (fact_index, proposition) in propositions {
            if let Proposition::IeeeFloatIntegerExact { source, target } = proposition
                && let Ok(carrier) = semantic_vocabulary::fixed_integer_type(*target)
                && let Ok(rows) =
                    semantic_vocabulary::float_integer_preconditions(source.clone(), carrier)
            {
                for row in rows {
                    preconditions.push((row, fact_index));
                }
            }
            if let Some(subject) = float_integer_equality_subject(proposition) {
                subjects.push((subject.clone(), fact_index));
            }
        }
        if subjects.len() > 1 {
            subjects.sort_unstable_by(|left, right| {
                left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1))
            });
            subjects.dedup_by(|right, left| left.0 == right.0);
        }
        if preconditions.len() > 1 {
            preconditions.sort_unstable_by(|left, right| {
                left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1))
            });
            preconditions.dedup_by(|right, left| left.0 == right.0);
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
            .map(|subject_position| self.subjects[subject_position].1)
    }
    fn precondition(&self, goal: &Proposition) -> Option<usize> {
        self.preconditions
            .binary_search_by(|(existing, _)| existing.cmp(goal))
            .ok()
            .map(|precondition_position| self.preconditions[precondition_position].1)
    }
}

impl Prover<'_> {
    pub(in crate::proofs::prove) fn float_integer_conversion(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (precondition_fact, candidates) = {
            let equalities = self
                .float_integer_equalities
                .get_or_init(|| Equalities::new(&self.facts));
            let precondition_fact = equalities.precondition(goal);
            let candidates = if precondition_fact.is_some() {
                [None, None]
            } else {
                match goal {
                    Proposition::IeeeFloatIntegerExact { source, .. } => {
                        [equalities.get(source), None]
                    }
                    Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                        [equalities.get(left), equalities.get(right)]
                    }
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
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => [None, None],
                }
            };
            (precondition_fact, candidates)
        };
        if let Some(index) = precondition_fact {
            return Some(node(
                goal.clone(),
                ProofRule::FloatIntegerConversion {
                    premise: Arc::new(self.facts[index].proof(&self.facts)),
                    computed: None,
                },
            ));
        }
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

#[cfg(test)]
mod tests {
    use semantic_vocabulary::{
        IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType,
        Proposition, ScalarTerm, ScalarType, ValueId,
    };

    use super::Equalities;

    fn float_var(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).expect("non-zero value id"),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        )
    }

    fn float_lit(bits: u64) -> ScalarTerm {
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(bits))
    }

    #[test]
    fn float_integer_equalities_keep_earliest_fact_per_subject_and_precondition() {
        let equality_subject = float_var(1);
        let exact_conversion_source = float_var(2);
        let one = float_lit(1.0_f64.to_bits());
        let two = float_lit(2.0_f64.to_bits());
        let target = IntegerType::new(IntegerSign::Signed, 64).expect("i64");

        let props = [
            Proposition::Truth,
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format: IeeeFloatFormat::Binary64,
                left: equality_subject.clone(),
                right: one.clone(),
            },
            Proposition::IeeeFloatIntegerExact {
                source: exact_conversion_source.clone(),
                target,
            },
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format: IeeeFloatFormat::Binary64,
                left: equality_subject.clone(),
                right: two,
            },
            Proposition::IeeeFloatIntegerExact {
                source: exact_conversion_source.clone(),
                target,
            },
        ];

        let table = Equalities::from_propositions(props.iter().enumerate());
        // Subject `x` appears at facts 1 and 3: earliest fact (1) must win.
        assert_eq!(table.get(&equality_subject), Some(1));
        assert_eq!(table.get(&exact_conversion_source), None);

        // Preconditions derived from `IeeeFloatIntegerExact(y, i64)` appear at facts 2 and 4:
        // earliest fact (2) must win for every derived precondition row.
        let carrier = semantic_vocabulary::fixed_integer_type(target).expect("fixed i64");
        let expected_rows =
            semantic_vocabulary::float_integer_preconditions(exact_conversion_source, carrier)
                .expect("preconditions");
        assert!(!expected_rows.is_empty());
        for row in &expected_rows {
            assert_eq!(table.precondition(row), Some(2));
        }
    }
}
