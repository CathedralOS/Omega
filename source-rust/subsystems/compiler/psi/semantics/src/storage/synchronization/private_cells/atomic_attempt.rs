//! A single comparison can report a mismatch, commit the proposal, or match
//! without committing. Each case constrains both the payload and the resident.

use super::activation::Bindings;
use super::operands;
use super::storage::{Arrivals, Location, Storage, Stored};
use crate::synchronization::{
    progress::{ProgressFailure, ScalarFact},
    spin::CellUpdate,
};
use language_core::atomic::{
    AtomicCompareExchangeOnceResultCustody, AtomicCompareExchangeOutcomeCase as Outcome,
    AtomicCompareExchangeOutcomePayload as Payload,
};
use semantic_vocabulary::{ScalarType, StructuralCaseId, ValueId};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldType, StructuralOperationResult,
    StructuralPathSegment as Segment,
    types::{atomic_once_outcome_cases, atomic_once_result_is_plain},
};

fn include(alternatives: &mut Option<Stored>, value: Stored) {
    match alternatives {
        Some(values) => values.join(&value),
        None => *alternatives = Some(value),
    }
}

/// Partition the possible residents by comparison. A repeated entry input
/// equals itself. Independent entry inputs can still denote the same word.
fn compare(
    prior: &Stored,
    ty: ScalarType,
    expected: Option<ScalarFact>,
) -> (Option<Stored>, Option<Stored>) {
    let mut matched = None;
    let mut mismatched = None;
    if prior
        .visit_witnesses(ty, |observed, when| {
            let equal = match expected {
                Some(expected) if expected == observed => Some(true),
                Some(ScalarFact::Literal(_)) if matches!(observed, ScalarFact::Literal(_)) => {
                    Some(false)
                }
                _ => None,
            };
            if equal != Some(false) {
                // On equality the known literal, if present, is more precise
                // than an entry parameter with the same observed value.
                let value = match expected {
                    Some(literal @ ScalarFact::Literal(_)) => literal,
                    _ => observed,
                };
                include(&mut matched, Stored::scalar_when(value, when));
            }
            if equal != Some(true) {
                include(&mut mismatched, Stored::scalar_when(observed, when));
            }
        })
        .is_none()
    {
        return (Some(expected.into()), Some(prior.clone()));
    }
    if prior.includes_pending_provider() {
        include(&mut matched, expected.into());
        include(&mut mismatched, Stored::PENDING_PROVIDER);
    }
    (matched, mismatched)
}

pub(super) fn evaluate(
    bindings: &Bindings,
    storage: &mut Storage,
    target: Location,
    result: &StructuralOperationResult,
    custody: AtomicCompareExchangeOnceResultCustody,
    expected: ValueId,
    proposal: ValueId,
) -> Option<Location> {
    if !atomic_once_result_is_plain(result, custody) {
        return None;
    }
    let declaration = bindings.module.structural_type(result.structural_type)?;
    let field = declaration.shape.cases().first()?.fields.first()?;
    let StructuralFieldType::Scalar(ty) = field.field_type else {
        return None;
    };
    let cases = atomic_once_outcome_cases(declaration, ty, custody)?;
    let evaluate = |prior: &Stored, expected, proposal| {
        Attempt::from_operands(cases, custody, ty, prior, expected, proposal)
    };
    let attempt = if let (Some(expected), Some(proposal)) =
        (bindings.fact(&expected), bindings.fact(&proposal))
    {
        evaluate(&storage.get(&target), Some(*expected), Some(*proposal))?
    } else {
        operands::evaluate(
            bindings,
            storage,
            false,
            |branch, lookup| {
                evaluate(
                    &branch.get(&target),
                    lookup(expected, ty),
                    lookup(proposal, ty),
                )
                .ok_or(ProgressFailure::Unproved)
            },
            Attempt::join,
        )
        .ok()?
    };
    Some(storage.allocate_outcome(attempt.result, target, attempt.resident, attempt.effects))
}

/// All alternatives of one instruction share an observation identity. Join the
/// payloads and case-specific effects before the caller receives that identity.
struct Attempt {
    result: Stored,
    resident: Stored,
    effects: Vec<(StructuralCaseId, Stored)>,
}

impl Attempt {
    fn join(&mut self, other: Self, arrivals: &mut Arrivals<'_>) {
        arrivals.value(&mut self.result, &other.result);
        arrivals.value(&mut self.resident, &other.resident);
        for (tag, incoming) in other.effects {
            if let Some((_, resident)) = self.effects.iter_mut().find(|(case, _)| *case == tag) {
                arrivals.value(resident, &incoming);
            } else {
                self.effects.push((tag, incoming));
            }
        }
    }

    fn from_operands(
        cases: &[StructuralCaseDeclaration],
        custody: AtomicCompareExchangeOnceResultCustody,
        ty: ScalarType,
        prior: &Stored,
        expected: Option<ScalarFact>,
        proposal: Option<ScalarFact>,
    ) -> Option<Self> {
        let (matched, mismatched) = compare(prior, ty, expected);
        let committed = matched
            .as_ref()
            .zip(proposal)
            .map_or(Stored::Unknown, |(prior, value)| {
                prior.after_update(CellUpdate::Replace(value))
            });
        let proposal = Stored::from(proposal);
        let mut result = None;
        let mut next = None;
        let mut effects = Vec::new();
        for (case, schema) in cases.iter().zip(custody.outcome_identity.cases()) {
            let prior = match schema.case {
                Outcome::Mismatched => &mismatched,
                Outcome::Exchanged | Outcome::Uncommitted => &matched,
            };
            let Some(prior) = prior else { continue };
            let resident = if schema.case == Outcome::Exchanged {
                &committed
            } else {
                prior
            };
            let mut variant = Stored::variant(case.id);
            if let Some(payload) = schema.payload {
                let [field] = case.fields.as_slice() else {
                    return None;
                };
                let value = match payload {
                    Payload::Proposed => &proposal,
                    Payload::Observed | Payload::Displaced => prior,
                };
                *variant.project_mut(&[Segment::Case(case.id), Segment::Field(field.identity)]) =
                    value.clone();
            }
            include(&mut result, variant);
            include(&mut next, resident.clone());
            effects.push((case.id, resident.clone()));
        }
        Some(Self {
            result: result?,
            resident: next?,
            effects,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::synchronization::Scalar;

    #[test]
    fn a_conditional_exchange_keeps_each_word_on_its_original_branch() {
        use crate::synchronization::progress::condition::Assumption;
        let ty = ScalarType::Boolean;
        let branch = Assumption::boolean(Storage::default().observation(ty, false)).unwrap();
        let clear = ScalarFact::Literal(Scalar::Boolean(false));
        let set = ScalarFact::Literal(Scalar::Boolean(true));
        let mut prior = Stored::scalar_when(clear, &[branch]);
        prior.join(&Stored::scalar_when(set, &[branch.selected(false)]));

        let (matching, different) = compare(&prior, ty, Some(set));
        let mut resident = matching.unwrap().after_update(CellUpdate::Replace(set));
        resident.join(&different.unwrap());
        assert_eq!(resident.clone().under(&[branch]).scalar(ty), Some(clear));
        assert_eq!(
            resident.under(&[branch.selected(false)]).scalar(ty),
            Some(set)
        );
    }

    #[test]
    fn a_selected_provider_can_supply_a_different_word_from_the_local_alternative() {
        let mut prior = Stored::ZERO;
        prior.join(&Stored::PENDING_PROVIDER);
        for value in [false, true] {
            let expected = ScalarFact::Literal(Scalar::Boolean(value));
            let (matched, mismatched) = compare(&prior, ScalarType::Boolean, Some(expected));
            assert_eq!(matched.unwrap().scalar(ScalarType::Boolean), Some(expected));
            let mismatched = mismatched.unwrap();
            assert!(mismatched.includes_pending_provider());
            let mut local = Vec::new();
            mismatched.visit_scalars(ScalarType::Boolean, |word| local.push(word));
            if value {
                assert_eq!(local, [ScalarFact::Literal(Scalar::Boolean(false))]);
            } else {
                assert!(local.is_empty());
            }
        }
    }
}
