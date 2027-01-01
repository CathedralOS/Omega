// Support for `floats`: selects connected float-meaning equations from a flat
// CSR incidence index and asks the kernel to normalize only the selected component.

use std::collections::VecDeque;

use proof_admission::{FloatMeaningNormalizationError, check_float_meaning_normalization};
use semantic_vocabulary::ClauseIdentity;

use super::super::{ProofNode, ProofRule, Proposition, Prover, ScalarTerm, Unproven, node};

// Flat CSR incidence index over live float-meaning equations. Mirrors the
// layout in `proofs/floats/float_meaning.omg` so building the index takes
// O(E log E) without per-subject heap vectors, and connected-component BFS
// walks dense CSR edges with zero binary searches inside the traversal loop.
#[derive(Debug, Default)]
pub(in crate::proofs::prove) struct FloatMeaningIndex {
    subjects: Vec<ScalarTerm>, // Strictly sorted, unique non-literal terms; literals never bridge components.
    subject_equation_offsets: Vec<usize>, // CSR row offsets (`subjects.len() + 1`) into `subject_equations`.
    subject_equations: Vec<usize>, // Dense `meaning_equation_index` values incident to each subject.
    equation_fact_indices: Vec<usize>, // Dense `meaning_equation_index` -> ascending `Prover::facts` index.
    equation_subject_offsets: Vec<usize>, // CSR row offsets (`equation_fact_indices.len() + 1`) into `equation_subjects`.
    equation_subjects: Vec<usize>, // Dense `subject_index` values mentioned by each meaning equation.
}

impl FloatMeaningIndex {
    fn from_propositions<'p>(propositions: impl Iterator<Item = (usize, &'p Proposition)>) -> Self {
        let mut equation_fact_indices = Vec::new();
        let mut raw_pairs: Vec<(&'p ScalarTerm, usize)> = Vec::new();
        for (fact_index, proposition) in propositions {
            if let Proposition::DeclarationIdentity(clause) = proposition
                && clause.is_float_meaning()
            {
                let meaning_equation_index = equation_fact_indices.len();
                let mut has_subject = false;
                for source in subjects(clause) {
                    raw_pairs.push((source, meaning_equation_index));
                    has_subject = true;
                }
                if has_subject {
                    equation_fact_indices.push(fact_index);
                }
            }
        }
        if raw_pairs.is_empty() {
            return Self::default();
        }
        raw_pairs
            .sort_unstable_by(|left, right| left.0.cmp(right.0).then_with(|| left.1.cmp(&right.1)));
        raw_pairs.dedup_by(|right, left| left.1 == right.1 && left.0 == right.0);

        let equation_count = equation_fact_indices.len();
        let mut subjects = Vec::new();
        let mut subject_equation_offsets = Vec::new();
        let mut subject_equations = Vec::with_capacity(raw_pairs.len());
        let mut equation_subject_degrees = vec![0usize; equation_count];

        let mut pair_cursor = 0usize;
        while pair_cursor < raw_pairs.len() {
            let subject_term = raw_pairs[pair_cursor].0;
            subjects.push(subject_term.clone());
            subject_equation_offsets.push(subject_equations.len());
            while pair_cursor < raw_pairs.len() && raw_pairs[pair_cursor].0 == subject_term {
                let meaning_equation_index = raw_pairs[pair_cursor].1;
                subject_equations.push(meaning_equation_index);
                equation_subject_degrees[meaning_equation_index] += 1;
                pair_cursor += 1;
            }
        }
        subject_equation_offsets.push(subject_equations.len());

        let mut equation_subject_offsets = Vec::with_capacity(equation_count + 1);
        let mut running_offset = 0usize;
        for &degree in &equation_subject_degrees {
            equation_subject_offsets.push(running_offset);
            running_offset += degree;
        }
        equation_subject_offsets.push(running_offset);

        let mut equation_subjects = vec![0usize; running_offset];
        let mut write_cursors = equation_subject_offsets[..equation_count].to_vec();
        for subject_index in 0..subjects.len() {
            let eq_start = subject_equation_offsets[subject_index];
            let eq_end = subject_equation_offsets[subject_index + 1];
            for &meaning_equation_index in &subject_equations[eq_start..eq_end] {
                let write_pos = write_cursors[meaning_equation_index];
                equation_subjects[write_pos] = subject_index;
                write_cursors[meaning_equation_index] = write_pos + 1;
            }
        }

        Self {
            subjects,
            subject_equation_offsets,
            subject_equations,
            equation_fact_indices,
            equation_subject_offsets,
            equation_subjects,
        }
    }

    fn connected_fact_indices<'s>(
        &self,
        roots: impl Iterator<Item = &'s ScalarTerm>,
    ) -> Vec<usize> {
        if self.subjects.is_empty() {
            return Vec::new();
        }
        let mut visited_subjects = Vec::new();
        let mut pending: VecDeque<usize> = VecDeque::new();
        for root in roots {
            if let Ok(subject_index) = self
                .subjects
                .binary_search_by(|existing| existing.cmp(root))
            {
                if visited_subjects.is_empty() {
                    visited_subjects.resize(self.subjects.len(), false);
                }
                if !visited_subjects[subject_index] {
                    visited_subjects[subject_index] = true;
                    pending.push_back(subject_index);
                }
            }
        }
        if pending.is_empty() {
            return Vec::new();
        }
        let mut selected_equations = vec![false; self.equation_fact_indices.len()];
        let mut equations = Vec::new();
        while let Some(subject_index) = pending.pop_front() {
            let eq_start = self.subject_equation_offsets[subject_index];
            let eq_end = self.subject_equation_offsets[subject_index + 1];
            for &meaning_equation_index in &self.subject_equations[eq_start..eq_end] {
                if std::mem::replace(&mut selected_equations[meaning_equation_index], true) {
                    continue;
                }
                equations.push(self.equation_fact_indices[meaning_equation_index]);
                let subj_start = self.equation_subject_offsets[meaning_equation_index];
                let subj_end = self.equation_subject_offsets[meaning_equation_index + 1];
                for &next_subject_index in &self.equation_subjects[subj_start..subj_end] {
                    if !visited_subjects[next_subject_index] {
                        visited_subjects[next_subject_index] = true;
                        pending.push_back(next_subject_index);
                    }
                }
            }
        }
        if equations.len() > 1 && !equations.is_sorted() {
            equations.sort_unstable();
        }
        equations
    }
}

fn subjects(clause: &ClauseIdentity) -> impl Iterator<Item = &ScalarTerm> {
    clause
        .float_sources()
        .filter(|source| !matches!(source, ScalarTerm::IeeeFloatLiteral(_)))
}

impl Prover<'_> {
    pub(in crate::proofs::prove) fn float_meaning(
        &self,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        let Proposition::DeclarationIdentity(clause) = goal else {
            return Err("float meaning proof has a different goal form");
        };
        if !clause.is_float_meaning() {
            return Err("float meaning proof has a different goal form");
        }
        match check_float_meaning_normalization(goal, []) {
            Ok(()) => {
                return Ok(node(
                    goal.clone(),
                    ProofRule::FloatMeaningNormalization(Vec::new()),
                ));
            }
            Err(FloatMeaningNormalizationError::NotEstablished) => {}
            Err(
                FloatMeaningNormalizationError::WorkLimit
                | FloatMeaningNormalizationError::ValueLimit,
            ) => {
                return Err("float meaning proof exceeds the normalization budget");
            }
            Err(
                FloatMeaningNormalizationError::Malformed(_)
                | FloatMeaningNormalizationError::Semantic(_),
            ) => {
                return Err("float meaning goal has no valid catalog normalization");
            }
        }
        let equations = self.float_meaning_equations(subjects(clause));
        match check_float_meaning_normalization(
            goal,
            equations
                .iter()
                .map(|&index| self.facts[index].proposition()),
        ) {
            Ok(()) => Ok(node(
                goal.clone(),
                ProofRule::FloatMeaningNormalization(
                    equations
                        .into_iter()
                        .map(|index| self.facts[index].proof_arc(&self.facts))
                        .collect(),
                ),
            )),
            Err(FloatMeaningNormalizationError::NotEstablished) => {
                Err("the live float meaning equations do not establish exact representability")
            }
            Err(
                FloatMeaningNormalizationError::WorkLimit
                | FloatMeaningNormalizationError::ValueLimit,
            ) => Err("float meaning proof exceeds the normalization budget"),
            Err(
                FloatMeaningNormalizationError::Malformed(_)
                | FloatMeaningNormalizationError::Semantic(_),
            ) => Err("float meaning premises have no valid catalog normalization"),
        }
    }
    fn float_meaning_equations<'s>(
        &self,
        roots: impl Iterator<Item = &'s ScalarTerm>,
    ) -> Vec<usize> {
        // Inventory once into flat CSR tables. Each subject and each selected
        // equation is visited at most once; a large disconnected set of facts
        // does not become a closure table or a scan of every fact at each
        // reached endpoint.
        let indexed = self.float_meaning_index.get_or_init(|| {
            FloatMeaningIndex::from_propositions(
                self.facts
                    .iter()
                    .enumerate()
                    .map(|(fact_index, fact)| (fact_index, fact.proposition())),
            )
        });
        indexed.connected_fact_indices(roots)
    }

    /// Prove the IEEE comparison of concrete meanings with the existing literal
    /// judgment. The projection equations justify substituting its operands.
    pub(in crate::proofs::prove) fn comparison_from_meanings(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let comparison = match goal {
            Proposition::Implication {
                premise,
                conclusion,
            } if **conclusion == Proposition::Falsehood => premise.as_ref(),
            other @ Proposition::Truth
            | other @ Proposition::Falsehood
            | other @ Proposition::Atom(_)
            | other @ Proposition::CpuSupports(_)
            | other @ Proposition::Equal(..)
            | other @ Proposition::LessThan(..)
            | other @ Proposition::LessOrEqual(..)
            | other @ Proposition::IntegerMathEqual(..)
            | other @ Proposition::IntegerMathLessThan(..)
            | other @ Proposition::IntegerMathLessOrEqual(..)
            | other @ Proposition::IeeeFloatComparison { .. }
            | other @ Proposition::ScalarIeeeFloatComparison { .. }
            | other @ Proposition::StructuralCaseMembership { .. }
            | other @ Proposition::Conjunction(_)
            | other @ Proposition::Disjunction(_)
            | other @ Proposition::Implication { .. }
            | other @ Proposition::ContentConservation(_)
            | other @ Proposition::FloatIntegerConversion(_)
            | other @ Proposition::IeeeFloatIntegerExact { .. }
            | other @ Proposition::IntegerIeeeFloatExact { .. }
            | other @ Proposition::DeclarationIdentity(_)
            | other @ Proposition::IsMere(_)
            | other @ Proposition::Squash(_)
            | other @ Proposition::Boxed(_)
            | other @ Proposition::Universal { .. }
            | other @ Proposition::PortWritten { .. }
            | other @ Proposition::ModelSpecificWritten { .. } => other,
        };
        let Proposition::ScalarIeeeFloatComparison { left, right, .. } = comparison else {
            return None;
        };
        let indices = self.float_meaning_equations([left, right].into_iter());
        if indices.is_empty() {
            return None;
        }
        let [left_repr, right_repr] = proof_admission::float_comparison_representatives(
            left,
            right,
            indices
                .iter()
                .map(|&fact_index| self.facts[fact_index].proposition()),
        )
        .ok()?;
        let mut equations = Vec::with_capacity(2);
        for (subject, representative) in [(left, left_repr), (right, right_repr)] {
            if matches!(subject, ScalarTerm::IeeeFloatLiteral(_)) {
                continue;
            }
            let eq = Proposition::DeclarationIdentity(
                ClauseIdentity::float_projection_equality(
                    subject.clone(),
                    ScalarTerm::IeeeFloatLiteral(representative),
                )
                .ok()?,
            );
            if !equations.contains(&eq) {
                equations.push(eq);
            }
        }
        if equations.is_empty() {
            return self.closed(goal.clone());
        }
        proof_admission::closed_projection_comparison(goal, equations.iter())?;
        let equalities = equations
            .into_iter()
            .map(|eq| {
                std::sync::Arc::new(node(
                    eq,
                    ProofRule::FloatMeaningNormalization(
                        indices
                            .iter()
                            .map(|&fact_index| self.facts[fact_index].proof_arc(&self.facts))
                            .collect(),
                    ),
                ))
            })
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: std::sync::Arc::new(node(
                    Proposition::Truth,
                    ProofRule::Primitive(proof_admission::PrimitiveJudgment::Truth),
                )),
                equalities,
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::{
        ClauseIdentity, IeeeFloatFormat, IeeeFloatValue, Proposition, ScalarTerm, ScalarType,
        ValueId,
    };

    use super::FloatMeaningIndex;

    fn float_var(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).expect("non-zero value id"),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        )
    }

    fn float_lit(bits: u64) -> ScalarTerm {
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(bits))
    }

    fn meaning_eq(left: ScalarTerm, right: ScalarTerm) -> Proposition {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_projection_equality(left, right)
                .expect("float projection equality"),
        )
    }

    #[test]
    fn float_meaning_csr_selects_sorted_connected_component_and_ignores_literals() {
        let a = float_var(1);
        let b = float_var(2);
        let c = float_var(3);
        let d = float_var(4);
        let literal = float_lit(1.0_f64.to_bits());

        let props = [
            // fact 0: unrelated non-float-meaning fact
            Proposition::Truth,
            // fact 1: disconnected {d, lit}
            meaning_eq(d.clone(), literal.clone()),
            // fact 2: {b, c}
            meaning_eq(b.clone(), c.clone()),
            // fact 3: {a, b} (discovered first from root a, even though fact 2 has lower index)
            meaning_eq(a.clone(), b.clone()),
            // fact 4: {c, lit}
            meaning_eq(c.clone(), literal.clone()),
            // fact 5: duplicate subject {a, a}
            meaning_eq(a.clone(), a.clone()),
        ];

        let indexed = FloatMeaningIndex::from_propositions(props.iter().enumerate());
        assert_eq!(indexed.subjects.len(), 4);
        assert_eq!(indexed.equation_fact_indices, vec![1, 2, 3, 4, 5]);

        let reached = indexed.connected_fact_indices([&a, &literal].into_iter());
        assert_eq!(reached, vec![2, 3, 4, 5]);

        let literal_only = indexed.connected_fact_indices([&literal].into_iter());
        assert!(literal_only.is_empty());

        let disconnected = indexed.connected_fact_indices([&d].into_iter());
        assert_eq!(disconnected, vec![1]);
    }
}
