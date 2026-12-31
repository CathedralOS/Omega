// Integration tests for `terminal-work`, covering schedule costs, atomic
// budget exhaustion, payment refusal rollback, and dense/sparse attribution
// round-trips.

use semantic_vocabulary::{
    BoundaryMachineId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId,
    OperationId, PlaceId, ScalarType, ServiceId, ValueId,
};
use terminal_psi::{
    CrashCause, Operation, OperationKind, TerminalAffineCleanupAction, Terminator, ValueDeclaration,
};
use terminal_work::{
    WorkBudgetExhausted, WorkChargeSite, WorkMeter, WorkMeterError, WorkSchedule,
    WorkScheduleIdentity,
};

#[test]
fn schedule_identity_is_nonzero_and_independent() {
    assert_eq!(WorkScheduleIdentity::new(0), None);
    assert_eq!(WorkSchedule::CURRENT.identity().marker(), 1);
    assert_ne!(
        WorkScheduleIdentity::new(2).unwrap(),
        WorkSchedule::CURRENT.identity()
    );
}

#[test]
fn current_vocabulary_has_explicit_costs_and_attribution() {
    assert_eq!(
        WorkSchedule::CURRENT.operation_units(&OperationKind::BooleanConstant { value: true }),
        1,
        "every current Boolean operation has an explicit schedule cost"
    );
    assert_eq!(
        WorkSchedule::CURRENT.operation_units(&OperationKind::BooleanNot {
            operand: value_id(1),
        }),
        1,
        "Boolean logical not has one explicit schedule unit"
    );
    assert_eq!(
        WorkSchedule::CURRENT.operation_units(&OperationKind::BooleanEqual {
            left: value_id(1),
            right: value_id(2),
        }),
        1,
        "Boolean equality has one explicit schedule unit"
    );
    for kind in [
        OperationKind::IntegerLessThan {
            left: value_id(1),
            right: value_id(2),
        },
        OperationKind::IntegerLessOrEqual {
            left: value_id(1),
            right: value_id(2),
        },
        OperationKind::IntegerBitwiseAnd {
            left: value_id(1),
            right: value_id(2),
        },
        OperationKind::IntegerBitwiseOr {
            left: value_id(1),
            right: value_id(2),
        },
        OperationKind::IntegerBitwiseXor {
            left: value_id(1),
            right: value_id(2),
        },
        OperationKind::WrappingIntegerShiftLeft {
            value: value_id(1),
            count: value_id(2),
        },
        OperationKind::WrappingIntegerShiftRight {
            value: value_id(1),
            count: value_id(2),
        },
    ] {
        assert_eq!(
            WorkSchedule::CURRENT.operation_units(&kind),
            1,
            "each integer comparison, bitwise operation, or wrapping shift has one explicit schedule unit"
        );
    }
    for kind in [
        OperationKind::WriteOnlyPrimitiveStore {
            destination: place_id(1),
            path: Vec::new(),
            range_obligation: None,
            value: value_id(1),
        },
        OperationKind::WriteOnlyPrimitiveStore {
            destination: place_id(1),
            path: vec![terminal_psi::StructuralPathSegment::RuntimeIndex {
                index: value_id(2),
                obligation: ObligationId::new(1).unwrap(),
            }],
            range_obligation: None,
            value: value_id(1),
        },
        OperationKind::CallUnit {
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            arguments: Vec::new().into(),
            callee: MachineId::new(1).unwrap(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
        OperationKind::BoundaryCall {
            requirement_obligations: Vec::new().into(),
            boundary: BoundaryMachineId::new(1).unwrap(),
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            completion_receipts: Vec::new().into(),
        },
        OperationKind::PortWrite {
            service: ServiceId::new(1).unwrap(),
            port: 0x3f8,
            value: 0x5a,
        },
    ] {
        assert_eq!(
            WorkSchedule::CURRENT.operation_units(&kind),
            1,
            "every represented operation, including a primitive store, has the schedule's uniform one-unit cost"
        );
    }
    let operation = operation();
    let jump = Terminator::Jump {
        structural_arguments: Vec::new().into(),
        edge: edge_id(1),
        target: semantic_vocabulary::BlockId::new(2).unwrap(),
        arguments: vec![value_id(1)].into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        cleanup_actions: vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
            place_id(1),
        )]
        .into(),
    };
    let return_edge = Terminator::Return {
        edge: edge_id(2),
        value: value_id(1),
        cleanup_actions: Vec::new().into(),
    };
    let unit_return_edge = Terminator::ReturnUnit {
        edge: edge_id(4),
        cleanup_actions: Vec::new().into(),
    };
    let scalar_cleanup_edge = Terminator::Return {
        edge: edge_id(5),
        value: value_id(1),
        cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place_id(1))].into(),
    };
    let structural_return_edge = Terminator::ReturnStructural {
        edge: edge_id(6),
        source: place_id(1),
        returned_claims: vec![terminal_psi::StructuralResultClaimBinding {
            claim: semantic_vocabulary::ClaimId::new(1).unwrap(),
            path: [].into(),
        }],
        cleanup_actions: Vec::new().into(),
    };
    let crash_edge = Terminator::Crash {
        edge: edge_id(3),
        cause: CrashCause::Abort,
        site_guard: Vec::new(),
        frontier_lower_bound: Vec::new(),
    };
    assert_eq!(
        WorkSchedule::CURRENT.terminator_units(&crash_edge),
        1,
        "an explicit crash exit has one schedule unit"
    );
    assert_eq!(
        WorkSchedule::CURRENT.terminator_units(&unit_return_edge),
        1,
        "a value-less normal return has one explicit edge unit"
    );
    assert_eq!(
        WorkSchedule::CURRENT.terminator_units(&structural_return_edge),
        1,
        "a structural ownership transfer is one explicit edge unit"
    );
    let mut structural_meter = WorkMeter::with_budget(1);
    structural_meter
        .charge_terminator(&structural_return_edge)
        .unwrap();
    assert_eq!(
        structural_meter
            .usage()
            .at(WorkChargeSite::Edge(edge_id(6)))
            .unwrap()
            .units(),
        1
    );
    assert_eq!(
        WorkSchedule::CURRENT.terminator_units(&scalar_cleanup_edge),
        1,
        "a scalar return with no-code affine cleanup has one explicit edge unit"
    );
    let mut meter = WorkMeter::unbounded();

    meter.charge_operation(&operation).unwrap();
    meter.charge_terminator(&jump).unwrap();
    meter.charge_operation(&operation).unwrap();
    meter.charge_terminator(&return_edge).unwrap();

    assert_eq!(meter.usage().total_units(), 4);
    let operation_usage = meter
        .usage()
        .at(WorkChargeSite::Operation(operation_id(1)))
        .unwrap();
    assert_eq!(operation_usage.executions(), 2);
    assert_eq!(operation_usage.units(), 2);
    assert_eq!(
        meter
            .usage()
            .at(WorkChargeSite::Edge(edge_id(1)))
            .unwrap()
            .units(),
        1
    );
    assert_eq!(meter.usage().attribution().len(), 3);
}

#[test]
fn sponsor_budget_exhausts_atomically_before_execution() {
    let operation = operation();
    let mut meter = WorkMeter::with_budget(1);
    meter.charge_operation(&operation).unwrap();
    let usage_before = meter.usage().clone();

    assert_eq!(
        meter.charge_operation(&operation),
        Err(WorkMeterError::Exhausted(WorkBudgetExhausted {
            schedule: WorkSchedule::CURRENT.identity(),
            site: WorkChargeSite::Operation(operation_id(1)),
            required_units: 1,
            remaining_units: 0,
            work_used: 1,
        }))
    );
    assert_eq!(
        meter.charge_operation(&operation).unwrap_err().to_string(),
        "Work budget exhausted: 1 unit used, 0 remaining; next charge requires 1 (schedule 1)"
    );
    assert_eq!(meter.work_remaining(), Some(0));
    assert_eq!(meter.usage(), &usage_before);

    meter.replenish(1).unwrap();
    meter.charge_operation(&operation).unwrap();
    assert_eq!(meter.work_remaining(), Some(0));
    assert_eq!(meter.usage().total_units(), 2);
}

#[test]
fn primitive_local_actions_charge_one_unit_atomically_at_their_own_sites() {
    let establish = Operation {
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        id: operation_id(31),
        result: terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(
            terminal_psi::StructuralOperationResult {
                qualification_establishments: Vec::new().into(),
                place: place_id(23),
                structural_type: semantic_vocabulary::StructuralTypeId::new(7).unwrap(),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                claims: Vec::new().into(),
            },
        )),
        kind: OperationKind::EstablishPrimitiveLocal {
            range_obligation: None,
            value: value_id(11),
        },
    };
    let read = Operation {
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        id: operation_id(32),
        result: terminal_psi::OperationResult::Scalar(ValueDeclaration {
            qualifications: Default::default(),
            id: value_id(47),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            secrecy: Default::default(),
        }),
        kind: OperationKind::PrimitiveScalarRead {
            source: place_id(23),
            path: Vec::new(),
        },
    };
    let mut meter = WorkMeter::with_budget(0);
    for operation in [establish, read] {
        assert_eq!(WorkSchedule::CURRENT.operation_units(&operation.kind), 1);
        let usage_before = meter.usage().clone();
        assert_eq!(
            meter.charge_operation(&operation),
            Err(WorkMeterError::Exhausted(WorkBudgetExhausted {
                schedule: WorkSchedule::CURRENT.identity(),
                site: WorkChargeSite::Operation(operation.id),
                required_units: 1,
                remaining_units: 0,
                work_used: usage_before.total_units(),
            })),
        );
        assert_eq!(meter.usage(), &usage_before);
        meter.replenish(1).unwrap();
        meter.charge_operation(&operation).unwrap();
        assert_eq!(meter.work_remaining(), Some(0));
        let usage = meter
            .usage()
            .at(WorkChargeSite::Operation(operation.id))
            .unwrap();
        assert_eq!(usage.executions(), 1);
        assert_eq!(usage.units(), 1);
    }
    assert_eq!(meter.usage().total_units(), 2);
    assert_eq!(meter.usage().attribution().len(), 2);
}

#[test]
fn budget_replenishment_fails_closed_on_overflow() {
    let mut meter = WorkMeter::with_budget(u64::MAX);
    assert_eq!(meter.replenish(1), Err(WorkMeterError::BudgetOverflow));
    assert_eq!(meter.work_remaining(), Some(u64::MAX));
    assert_eq!(meter.usage().total_units(), 0);
}

#[test]
fn payment_refusal_leaves_new_and_existing_attribution_untouched() {
    use std::cell::Cell;
    use terminal_work::WorkPayment;

    struct TogglePayment(Cell<bool>);
    impl WorkPayment for TogglePayment {
        fn pay(&self, _units: u64) -> Result<(), String> {
            if self.0.get() {
                Ok(())
            } else {
                Err("sponsor refused".to_owned())
            }
        }
    }

    let op1 = operation();
    let mut op2 = operation();
    op2.id = operation_id(2);
    let mut meter = WorkMeter::with_payment(TogglePayment(Cell::new(true)), Some(3));
    meter.charge_operation(&op1).unwrap();
    let snapshot = meter.usage().clone();

    meter.payment().0.set(false);
    assert_eq!(
        meter.charge_operation(&op1),
        Err(WorkMeterError::PaymentRefused {
            site: WorkChargeSite::Operation(op1.id),
            reason: "sponsor refused".into(),
        })
    );
    assert_eq!(
        meter.charge_operation(&op2),
        Err(WorkMeterError::PaymentRefused {
            site: WorkChargeSite::Operation(op2.id),
            reason: "sponsor refused".into(),
        })
    );
    assert_eq!(meter.work_remaining(), Some(2));
    assert_eq!(meter.usage(), &snapshot);

    meter.payment().0.set(true);
    meter.charge_operation(&op1).unwrap();
    meter.charge_operation(&op2).unwrap();
    assert_eq!(meter.work_remaining(), Some(0));
    assert_eq!(meter.usage().total_units(), 3);
    assert_eq!(
        meter
            .usage()
            .at(WorkChargeSite::Operation(op1.id))
            .unwrap()
            .executions(),
        2
    );
    assert_eq!(
        meter
            .usage()
            .at(WorkChargeSite::Operation(op2.id))
            .unwrap()
            .executions(),
        1
    );
}

#[test]
fn dense_and_sparse_sites_preserve_canonical_order_and_record_round_trip() {
    let mut op_dense = operation();
    op_dense.id = operation_id(5);
    let mut op_sparse_hi = operation();
    op_sparse_hi.id = operation_id(100_000);
    let mut op_sparse_lo = operation();
    op_sparse_lo.id = operation_id(70_000);
    let edge_dense = Terminator::ReturnUnit {
        edge: edge_id(3),
        cleanup_actions: Vec::new().into(),
    };
    let edge_sparse = Terminator::ReturnUnit {
        edge: edge_id(90_000),
        cleanup_actions: Vec::new().into(),
    };

    let mut meter = WorkMeter::unbounded();
    meter.charge_terminator(&edge_sparse).unwrap();
    meter.charge_operation(&op_sparse_hi).unwrap();
    meter.charge_terminator(&edge_dense).unwrap();
    meter.charge_operation(&op_sparse_lo).unwrap();
    meter.charge_operation(&op_dense).unwrap();
    meter.charge_operation(&op_sparse_lo).unwrap();

    let keys: Vec<WorkChargeSite> = meter.usage().attribution().keys().collect();
    assert_eq!(
        keys,
        vec![
            WorkChargeSite::Operation(operation_id(5)),
            WorkChargeSite::Operation(operation_id(70_000)),
            WorkChargeSite::Operation(operation_id(100_000)),
            WorkChargeSite::Edge(edge_id(3)),
            WorkChargeSite::Edge(edge_id(90_000)),
        ]
    );
    assert_eq!(meter.usage().attribution().len(), 5);
    assert_eq!(meter.usage().total_units(), 6);
    assert_eq!(
        meter
            .usage()
            .at(WorkChargeSite::Operation(operation_id(70_000)))
            .unwrap()
            .executions(),
        2
    );

    let encoded = record_storage::encode(meter.usage(), record_storage::RecordLimits::default())
        .expect("encode WorkUsage");
    let decoded: terminal_work::WorkUsage =
        record_storage::decode(&encoded, record_storage::RecordLimits::default())
            .expect("decode WorkUsage");
    assert_eq!(&decoded, meter.usage());
}

#[test]
fn dense_gap_and_sparse_tail_fast_paths_preserve_counts() {
    let mut op_dense_hi = operation();
    op_dense_hi.id = operation_id(12);
    let mut op_dense_gap = operation();
    op_dense_gap.id = operation_id(4);
    let mut op_sparse_first = operation();
    op_sparse_first.id = operation_id(80_000);
    let mut op_sparse_tail = operation();
    op_sparse_tail.id = operation_id(120_000);

    let mut meter = WorkMeter::unbounded();
    // Allocate dense slot 12 first, then backfill unpopulated slot 4, then hit slot 4 again.
    meter.charge_operation(&op_dense_hi).unwrap();
    meter.charge_operation(&op_dense_gap).unwrap();
    meter.charge_operation(&op_dense_gap).unwrap();
    // Populate sparse ascending and hit the sparse tail twice.
    meter.charge_operation(&op_sparse_first).unwrap();
    meter.charge_operation(&op_sparse_tail).unwrap();
    meter.charge_operation(&op_sparse_tail).unwrap();

    assert_eq!(meter.usage().attribution().len(), 4);
    assert_eq!(meter.usage().total_units(), 6);
    assert_eq!(
        meter
            .usage()
            .at(WorkChargeSite::Operation(operation_id(4)))
            .unwrap()
            .executions(),
        2
    );
    assert_eq!(
        meter
            .usage()
            .at(WorkChargeSite::Operation(operation_id(120_000)))
            .unwrap()
            .executions(),
        2
    );

    let encoded = record_storage::encode(meter.usage(), record_storage::RecordLimits::default())
        .expect("encode WorkUsage");
    let decoded: terminal_work::WorkUsage =
        record_storage::decode(&encoded, record_storage::RecordLimits::default())
            .expect("decode WorkUsage");
    assert_eq!(&decoded, meter.usage());
}

fn operation() -> Operation {
    let scalar_type = ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 32).expect("valid test integer type"),
    );
    Operation {
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        id: operation_id(1),
        result: terminal_psi::OperationResult::Scalar(ValueDeclaration {
            qualifications: Default::default(),
            id: value_id(1),
            scalar_type,
            secrecy: Default::default(),
        }),
        kind: OperationKind::IntegerConstant {
            value: IntegerValue::Signed(7),
        },
    }
}

fn operation_id(raw: u64) -> OperationId {
    OperationId::new(raw).expect("test operation identity is nonzero")
}

fn edge_id(raw: u64) -> EdgeId {
    EdgeId::new(raw).expect("test edge identity is nonzero")
}

fn value_id(raw: u64) -> ValueId {
    ValueId::new(raw).expect("test value identity is nonzero")
}

fn place_id(raw: u64) -> PlaceId {
    PlaceId::new(raw).unwrap()
}

#[test]
fn verified_and_deferred_metering_match_reference_usage_for_dense_and_sparse_sites() {
    let dense_op = operation_id(3);
    let sparse_op = operation_id(100_005);
    let dense_edge = edge_id(2);
    let sparse_edge = edge_id(90_001);

    let mut reference = WorkMeter::with_budget(50);
    let mut verified = WorkMeter::with_budget(50);
    let mut deferred = WorkMeter::with_budget(50);

    let mut op_dense = operation();
    op_dense.id = dense_op;
    let mut op_sparse = operation();
    op_sparse.id = sparse_op;
    let jump_dense = Terminator::Jump {
        edge: dense_edge,
        target: semantic_vocabulary::BlockId::new(1).unwrap(),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    };
    let jump_sparse = Terminator::Jump {
        edge: sparse_edge,
        target: semantic_vocabulary::BlockId::new(1).unwrap(),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    };

    for _ in 0..4 {
        reference.charge_operation(&op_dense).unwrap();
        reference.charge_operation(&op_sparse).unwrap();
        reference.charge_terminator(&jump_dense).unwrap();
        reference.charge_terminator(&jump_sparse).unwrap();

        verified.charge_verified_operation(dense_op, 1).unwrap();
        verified.charge_verified_operation(sparse_op, 1).unwrap();
        verified.charge_verified_edge(dense_edge, 1).unwrap();
        verified.charge_verified_edge(sparse_edge, 1).unwrap();
    }

    assert_eq!(deferred.deferred_work_headroom(), Some(50));
    deferred.commit_deferred_total(16);
    deferred.attribute_deferred_operation(dense_op, 1, 4);
    deferred.attribute_deferred_operation(sparse_op, 1, 4);
    deferred.attribute_deferred_edge(dense_edge, 1, 4);
    deferred.attribute_deferred_edge(sparse_edge, 1, 4);

    assert_eq!(verified.work_remaining(), reference.work_remaining());
    assert_eq!(deferred.work_remaining(), reference.work_remaining());
    assert_eq!(verified.usage(), reference.usage());
    assert_eq!(deferred.usage(), reference.usage());
    assert_eq!(
        deferred.usage().attribution().iter().collect::<Vec<_>>(),
        reference.usage().attribution().iter().collect::<Vec<_>>()
    );
}

#[test]
fn deferred_headroom_disabled_for_custom_payment_and_verified_enforces_limits() {
    struct RefusingPayment;
    impl terminal_work::WorkPayment for RefusingPayment {
        fn pay(&self, _units: u64) -> Result<(), String> {
            Err("denied".to_string())
        }
    }

    let mut custom = WorkMeter::with_payment(RefusingPayment, Some(10));
    assert_eq!(custom.deferred_work_headroom(), None);
    let refused = custom.charge_verified_operation(operation_id(1), 1);
    assert!(matches!(
        refused,
        Err(WorkMeterError::PaymentRefused {
            site: WorkChargeSite::Operation(id),
            ..
        }) if id == operation_id(1)
    ));
    assert_eq!(custom.usage().total_units(), 0);
    assert_eq!(custom.work_remaining(), Some(10));

    let mut bounded = WorkMeter::with_budget(1);
    bounded
        .charge_verified_operation(operation_id(2), 1)
        .unwrap();
    let exhausted = bounded.charge_verified_edge(edge_id(7), 1);
    assert_eq!(
        exhausted,
        Err(WorkMeterError::Exhausted(WorkBudgetExhausted {
            schedule: WorkSchedule::CURRENT.identity(),
            site: WorkChargeSite::Edge(edge_id(7)),
            required_units: 1,
            remaining_units: 0,
            work_used: 1,
        }))
    );
    assert_eq!(bounded.usage().total_units(), 1);
    assert_eq!(bounded.usage().at(WorkChargeSite::Edge(edge_id(7))), None);
}
