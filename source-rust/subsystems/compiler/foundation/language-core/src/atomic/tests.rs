// Unit tests verifying the atomic memory-ordering legality matrix, operation
// plans, and two-axis compare-exchange outcome schemas in `atomic.rs`.

use super::MemoryOrdering as O;

#[test]
fn operation_legality_matches_the_c11_matrix() {
    assert!(O::NoOrdering.valid_for_load());
    assert!(O::Receive.valid_for_load());
    assert!(O::GlobalOrder.valid_for_load());
    assert!(!O::Publish.valid_for_load());
    assert!(!O::ReceivePublish.valid_for_load());

    assert!(O::NoOrdering.valid_for_store());
    assert!(O::Publish.valid_for_store());
    assert!(O::GlobalOrder.valid_for_store());
    assert!(!O::Receive.valid_for_store());
    assert!(!O::ReceivePublish.valid_for_store());

    assert!(O::Receive.valid_compare_exchange_failure(O::ReceivePublish));
    assert!(O::GlobalOrder.valid_compare_exchange_failure(O::GlobalOrder));
    assert!(!O::Publish.valid_compare_exchange_failure(O::GlobalOrder));
    assert!(!O::GlobalOrder.valid_compare_exchange_failure(O::Receive));
    assert!(!O::Receive.valid_compare_exchange_failure(O::Publish));
}

#[test]
fn operation_plan_keeps_compare_exchange_axes_separate() {
    let decisive = super::AtomicOrderingPlan::CompareExchange {
        success: O::ReceivePublish,
        failure: O::Receive,
    };
    let once = super::AtomicOrderingPlan::CompareExchangeOnce {
        success: O::ReceivePublish,
        failure: O::Receive,
    };
    assert_ne!(decisive, once);
    assert_eq!(decisive.success(), O::ReceivePublish);
    assert_eq!(decisive.failure(), Some(O::Receive));
    assert_eq!(once.success(), O::ReceivePublish);
    assert_eq!(once.failure(), Some(O::Receive));
    assert_eq!(
        super::AtomicOrderingPlan::Load(O::GlobalOrder).failure(),
        None
    );
}

#[test]
fn observing_compare_exchange_operations_have_closed_distinct_result_shapes() {
    use super::{
        AtomicObservingCompareExchangeOperation as Operation,
        AtomicObservingCompareExchangeResultShape as Shape,
    };

    assert_eq!(
        Operation::Decisive.result_shape(),
        Shape::ExchangedOrMismatchedObserved
    );
    assert_eq!(
        Operation::SingleAttempt.result_shape(),
        Shape::ExchangedOrMismatchedOrUncommittedObserved
    );
    assert_eq!(
        Operation::Decisive.outcome_identity(),
        Shape::ExchangedOrMismatchedObserved.outcome_identity()
    );
    assert_eq!(
        Operation::SingleAttempt.outcome_identity(),
        Shape::ExchangedOrMismatchedOrUncommittedObserved.outcome_identity()
    );
}

#[test]
fn each_exchange_member_selects_its_exact_outcome_and_attempt() {
    use super::{
        AtomicCellMember, AtomicCompareExchangeOutcomeIdentity as Outcome,
        AtomicExpressionResultCustody, AtomicOrderingPlan, MemoryOrdering,
    };
    let success = MemoryOrdering::ReceivePublish;
    let failure = MemoryOrdering::Receive;
    let decisive = AtomicOrderingPlan::CompareExchange { success, failure };
    let single = AtomicOrderingPlan::CompareExchangeOnce { success, failure };
    assert!(!AtomicExpressionResultCustody::Scalar.is_valid_for(decisive));
    assert!(!AtomicExpressionResultCustody::Scalar.is_valid_for(single));
    let observed = AtomicExpressionResultCustody::ObservedWord;
    assert!(observed.is_valid_for(decisive));
    assert!(!observed.is_valid_for(single));
    assert!(!observed.is_valid_for(AtomicOrderingPlan::Swap(success)));
    assert!(!observed.has_structural_result());
    for (name, outcome, expected, other) in [
        (
            "compare_exchange",
            Outcome::AtomicCompareExchangeOutcome,
            decisive,
            single,
        ),
        (
            "try_exchange",
            Outcome::AtomicTryExchangeOutcome,
            decisive,
            single,
        ),
        (
            "compare_exchange_once",
            Outcome::AtomicCompareExchangeOnceOutcome,
            single,
            decisive,
        ),
        (
            "try_exchange_once",
            Outcome::AtomicTryExchangeOnceOutcome,
            single,
            decisive,
        ),
    ] {
        assert_eq!(
            AtomicCellMember::from_name(name),
            Some(AtomicCellMember::Exchange(outcome))
        );
        let result = AtomicExpressionResultCustody::Exchange(outcome);
        assert!(result.is_valid_for(expected));
        assert!(!result.is_valid_for(other));
    }
}

#[test]
fn compare_exchange_outcomes_retain_the_complete_settled_two_axis_schema() {
    use super::{
        AtomicCompareExchangeAttemptAxis as Attempt,
        AtomicCompareExchangeObservationAxis as Observation,
        AtomicCompareExchangeOutcomeCase as Case,
        AtomicCompareExchangeOutcomeCaseSchema as CaseSchema,
        AtomicCompareExchangeOutcomeIdentity as Identity,
        AtomicCompareExchangeOutcomePayload as Payload,
    };

    macro_rules! case {
        ($case:ident => $tag:literal => $payload:expr) => {
            CaseSchema {
                case: Case::$case,
                tag: $tag,
                payload: $payload,
            }
        };
    }

    let expected = [
        (
            Identity::AtomicCompareExchangeOutcome,
            "AtomicCompareExchangeOutcome",
            Attempt::Decisive,
            Observation::Observing,
            vec![
                case!(Mismatched => 0 => Some(Payload::Observed)),
                case!(Exchanged => 1 => None),
            ],
        ),
        (
            Identity::AtomicCompareExchangeOnceOutcome,
            "AtomicCompareExchangeOnceOutcome",
            Attempt::SingleAttempt,
            Observation::Observing,
            vec![
                case!(Mismatched => 0 => Some(Payload::Observed)),
                case!(Exchanged => 1 => None),
                case!(Uncommitted => 2 => Some(Payload::Observed)),
            ],
        ),
        (
            Identity::AtomicTryExchangeOutcome,
            "AtomicTryExchangeOutcome",
            Attempt::Decisive,
            Observation::NonObserving,
            vec![
                case!(Mismatched => 0 => Some(Payload::Proposed)),
                case!(Exchanged => 1 => Some(Payload::Displaced)),
            ],
        ),
        (
            Identity::AtomicTryExchangeOnceOutcome,
            "AtomicTryExchangeOnceOutcome",
            Attempt::SingleAttempt,
            Observation::NonObserving,
            vec![
                case!(Mismatched => 0 => Some(Payload::Proposed)),
                case!(Exchanged => 1 => Some(Payload::Displaced)),
                case!(Uncommitted => 2 => Some(Payload::Proposed)),
            ],
        ),
    ];

    for (index, (identity, name, attempt, observation, cases)) in expected.into_iter().enumerate() {
        assert_eq!(Identity::ALL[index], identity);
        assert_eq!(identity.name(), name);
        assert_eq!(identity.type_parameters(), ["T"]);
        assert_eq!(identity.attempt(), attempt);
        assert_eq!(identity.observation(), observation);
        assert_eq!(Identity::from_axes(attempt, observation), identity);
        assert_eq!(identity.cases(), cases);
    }

    assert_eq!(Case::Mismatched.name(), "Mismatched");
    assert_eq!(Case::Exchanged.name(), "Exchanged");
    assert_eq!(Case::Uncommitted.name(), "Uncommitted");
    assert_eq!(Payload::Observed.field_name(), "observed");
    assert_eq!(Payload::Proposed.field_name(), "proposed");
    assert_eq!(Payload::Displaced.field_name(), "displaced");
    assert!(
        [Payload::Observed, Payload::Proposed, Payload::Displaced]
            .into_iter()
            .all(|payload| payload.type_parameter_name() == "T")
    );
}
