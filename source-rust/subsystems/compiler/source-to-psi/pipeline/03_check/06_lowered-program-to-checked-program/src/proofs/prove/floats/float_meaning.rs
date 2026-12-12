//! Select connected meaning equations, then ask the independent checker to
//! normalize them. Only selected facts expand into actual premise proofs.
//! IEEE comparisons and raw stored-value equalities are not meaning equations;
//! ordinary value-equality transport handles genuine scalar copies separately.

use std::collections::VecDeque;

use proof_admission::{FloatMeaningNormalizationError, check_float_meaning_normalization};
use semantic_vocabulary::ClauseIdentity;

use super::super::{ProofNode, ProofRule, Proposition, Prover, ScalarTerm, Unproven, node};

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
        // Inventory once. Each subject and each selected equation is visited
        // once; a large disconnected set of facts does not become a closure
        // table or a scan of every fact at each reached endpoint.
        let indexed = self.float_meaning_index.get_or_init(|| {
            let mut indexed: Vec<(ScalarTerm, Vec<usize>)> = Vec::new();
            for (index, fact) in self.facts.iter().enumerate() {
                if let Proposition::DeclarationIdentity(clause) = fact.proposition()
                    && clause.is_float_meaning()
                {
                    for source in subjects(clause) {
                        match indexed.binary_search_by(|(existing, _)| existing.cmp(source)) {
                            Ok(pos) => indexed[pos].1.push(index),
                            Err(pos) => indexed.insert(pos, (source.clone(), vec![index])),
                        }
                    }
                }
            }
            indexed
        });
        if indexed.is_empty() {
            return Vec::new();
        }
        let mut visited = Vec::new();
        let mut pending: VecDeque<usize> = VecDeque::new();
        for root in roots {
            if let Ok(index_pos) = indexed.binary_search_by(|(existing, _)| existing.cmp(root)) {
                if visited.is_empty() {
                    visited.resize(indexed.len(), false);
                }
                if !visited[index_pos] {
                    visited[index_pos] = true;
                    pending.push_back(index_pos);
                }
            }
        }
        if pending.is_empty() {
            return Vec::new();
        }
        let mut selected = vec![false; self.facts.len()];
        let mut equations = Vec::new();
        while let Some(index_pos) = pending.pop_front() {
            for &index in &indexed[index_pos].1 {
                if std::mem::replace(&mut selected[index], true) {
                    continue;
                }
                equations.push(index);
                let Proposition::DeclarationIdentity(clause) = self.facts[index].proposition()
                else {
                    unreachable!("indexed meaning equation")
                };
                for source in subjects(clause) {
                    if let Ok(next_pos) =
                        indexed.binary_search_by(|(existing, _)| existing.cmp(source))
                        && !visited[next_pos]
                    {
                        visited[next_pos] = true;
                        pending.push_back(next_pos);
                    }
                }
            }
        }
        if equations.len() > 1 && !equations.is_sorted() {
            equations.sort_unstable();
        }
        equations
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
            other => other,
        };
        let Proposition::ScalarIeeeFloatComparison { left, right, .. } = comparison else {
            return None;
        };
        let indices = self.float_meaning_equations([left, right].into_iter());
        if indices.is_empty() {
            return None;
        }
        let [l, r] = proof_admission::float_comparison_representatives(
            left,
            right,
            indices.iter().map(|&i| self.facts[i].proposition()),
        )
        .ok()?;
        let mut equations = Vec::with_capacity(2);
        for (subject, representative) in [(left, l), (right, r)] {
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
                            .map(|&i| self.facts[i].proof_arc(&self.facts))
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
