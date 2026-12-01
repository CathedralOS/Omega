use super::{
    ActivationDemandReport, ResidentExecutionChain, TaskStorage, check_plan,
    validate_shared_execution_capacity,
};
use build_providers::plans::{ProviderBinding, ProviderPlan, ProviderPlanRow, ServiceMethod};
use build_providers::selections::SelectedProviderPlanFacts;
use target::TargetProfile;
use terminal_psi::*;

fn provider() -> SelectedProviderPlanFacts {
    let mut plan = ProviderPlan {
        name: "runtime".into(),
        provider_type: "TaskRunner".into(),
        provider_declaration: Some("SelectedRunner".into()),
        row_numeric_realizations: vec![None],
        target: "linux_x86_64".into(),
        ..Default::default()
    };
    let schema = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    schema.trait_name = schema.identities.intern("TaskRuntime");
    schema.methods.push(ServiceMethod {
        name: "start".into(),
        requirement_owner: "TaskRuntime".into(),
        requirement_identity: schema.identities.intern("TaskRuntime::start"),
        ..Default::default()
    });
    let start = plan.identities.intern("TaskRuntime::start");
    plan.rows.push(ProviderPlanRow {
        method: "start".into(),
        requirement_identity: start,
        declared_requirement_identity: start,
        calling_signature: None,
        requirement_lifetime_partition: Vec::new(),
        admitted_same_stack_bytes: 0,
        binding: ProviderBinding::CheckedAdapter {
            machine_identity: plan.identities.intern("TaskRunner::start"),
            machine_package_identity: None,
        },
    });
    SelectedProviderPlanFacts::from_selected_plans(vec![plan]).unwrap()
}

fn demands() -> (Vec<TerminalTaskActivationDemand>, TerminalIdentityTable) {
    let mut table = TerminalIdentityTableBuilder::default();
    let start = table.intern("TaskRuntime::start");
    let owner = table.intern("TaskRuntime");
    let job = table.intern("Worker::run");
    let unit = table.intern("unit");
    let frame = TerminalTaskFrame {
        identity: 7,
        machine_callable_identity: job,
        entry: job,
        may_suspend: true,
        states: vec![],
        calls: vec![],
        unresolved_calls: vec![],
    };
    let demand = TerminalTaskActivationDemand {
        origin: terminal_psi::TerminalActivationOrigin::TaskRuntime(
            terminal_psi::TerminalTaskRuntimeSelection {
                operation: TerminalTaskStartOperation::Start,
                requirement_callable_identity: start,
                requirement_owner_path: owner,
                requirement_owner_package: None,
                requirement_in_scope: true,
                authored_requirement_identity: start,
                storage: TerminalActivationStorage::Fixed,
            },
        ),
        report_fingerprint: 1,
        machine_callable_identity: job,
        entry: job,
        entry_report_fingerprint: 2,
        contract_report_fingerprint: 3,
        specialization_commitment: [4; 32],
        specialization_report_fingerprint: 4,
        may_suspend: true,
        may_block: false,
        cancellation_required: false,
        signature_arguments: vec![],
        signature_outcome: TerminalTaskSignatureValue {
            value_type: TerminalTaskValueType::Unit,
            normalized_identity: unit,
            is_mutable: false,
        },
        root_frame: frame.identity,
        frames: vec![frame],
        crossings: vec![TerminalTaskSuspensionCrossing {
            identity: 11,
            live_carry: vec![TerminalTaskLiveCarry {
                place: 12,
                value_type: 13,
                storage: TerminalTaskCarryStorage::Local,
                claims: vec![14],
            }],
        }],
    };
    (vec![demand], table.build())
}

#[test]
fn the_selected_task_runtime_must_cover_the_published_requirement() {
    let (input, identities) = demands();
    let storage = TaskStorage::new(
        std::iter::empty(),
        Default::default(),
        TargetProfile::LinuxX64,
    )
    .unwrap();
    assert!(
        check_plan(
            &input[0],
            &identities,
            &provider(),
            TargetProfile::LinuxX64,
            &storage,
            None,
        )
        .is_ok()
    );
    let diagnostics = check_plan(
        &input[0],
        &identities,
        &SelectedProviderPlanFacts::default(),
        TargetProfile::LinuxX64,
        &storage,
        None,
    )
    .unwrap_err();
    assert_eq!(
        diagnostics[0].message,
        "TaskRuntime boundary slot has no retained selected provider plan"
    );
}

#[test]
fn activation_checks_keep_the_frame_graph_and_suspension_obligations() {
    let (input, identities) = demands();
    let storage = TaskStorage::new(
        std::iter::empty(),
        Default::default(),
        TargetProfile::LinuxX64,
    )
    .unwrap();
    let check = |input: &[TerminalTaskActivationDemand]| {
        check_plan(
            &input[0],
            &identities,
            &provider(),
            TargetProfile::LinuxX64,
            &storage,
            None,
        )
        .unwrap_err()[0]
            .message
            .clone()
    };
    let mut cyclic = input.clone();
    cyclic[0].frames[0]
        .calls
        .push(TerminalTaskFrameCall { callee: 7 });
    assert!(check(&cyclic).contains("non-lowered call cycle"));
    let mut missing = input.clone();
    missing[0].frames[0]
        .calls
        .push(TerminalTaskFrameCall { callee: 99 });
    assert!(check(&missing).contains("calls missing checked frame"));
    let mut duplicate = input;
    duplicate[0].crossings[0].live_carry[0].claims.push(14);
    assert!(check(&duplicate).contains("duplicate claim"));
}

#[test]
fn a_caller_demand_uses_its_reached_worker_and_storage_on_each_target() {
    use semantic_vocabulary::{BoundaryMachineId, MachineId};
    let (mut input, identities) = demands();
    let providers = SelectedProviderPlanFacts::default();
    let selected = TerminalPreparedActivationEntry {
        preparation: BoundaryMachineId::new(1).unwrap(),
        entry_machine: MachineId::new(2).unwrap(),
        storage: TerminalActivationStorage::Fixed,
    };
    input[0].origin = TerminalActivationOrigin::Caller(selected);
    let check = |demand: &TerminalTaskActivationDemand, prepared, profile| {
        let storage = TaskStorage::new(std::iter::empty(), Default::default(), profile).unwrap();
        check_plan(demand, &identities, &providers, profile, &storage, prepared)
    };
    assert!(check(&input[0], Some(selected), TargetProfile::LinuxX64).is_ok());
    let other = TerminalPreparedActivationEntry {
        entry_machine: MachineId::new(3).unwrap(),
        ..selected
    };
    for prepared in [None, Some(other)] {
        assert!(
            check(&input[0], prepared, TargetProfile::LinuxX64).unwrap_err()[0]
                .message
                .contains("differs from its reached preparation")
        );
    }
    assert!(check(&input[0], Some(selected), TargetProfile::LinuxArm64).is_ok());
    let other_storage = TerminalPreparedActivationEntry {
        storage: TerminalActivationStorage::Split,
        ..selected
    };
    assert!(
        check(&input[0], Some(other_storage), TargetProfile::LinuxX64).unwrap_err()[0]
            .message
            .contains("differs from its reached preparation")
    );
}

#[test]
fn fixed_and_split_plans_report_retained_and_execution_demand_separately() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let (mut input, identities) = demands();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u64_resident = TerminalTaskResidentValue {
        value_type: TerminalTaskValueType::Scalar(u64_ty),
        normalized_identity: input[0].entry,
    };
    // Root frame can suspend (small local frame); non-suspending leaf chain holds 16 u64 values.
    let callable = input[0].machine_callable_identity;
    let entry = input[0].entry;
    let helper_id = 19u64;
    let leaf_id = 23u64;
    let deep_residents = vec![u64_resident.clone(); 8];
    input[0].frames[0].calls = vec![TerminalTaskFrameCall { callee: helper_id }];
    input[0].frames.push(TerminalTaskFrame {
        identity: helper_id,
        machine_callable_identity: callable,
        entry,
        may_suspend: false,
        states: vec![TerminalTaskFrameState {
            state: entry,
            resident: deep_residents.clone(),
            crossing_arguments: vec![],
        }],
        calls: vec![TerminalTaskFrameCall { callee: leaf_id }],
        unresolved_calls: vec![],
    });
    input[0].frames.push(TerminalTaskFrame {
        identity: leaf_id,
        machine_callable_identity: callable,
        entry,
        may_suspend: false,
        states: vec![TerminalTaskFrameState {
            state: entry,
            resident: deep_residents,
            crossing_arguments: vec![],
        }],
        calls: vec![],
        unresolved_calls: vec![],
    });

    let storage = TaskStorage::new(
        std::iter::empty(),
        Default::default(),
        TargetProfile::LinuxX64,
    )
    .unwrap();
    let fixed_report = check_plan(
        &input[0],
        &identities,
        &provider(),
        TargetProfile::LinuxX64,
        &storage,
        None,
    )
    .unwrap();
    assert_eq!(
        fixed_report,
        ActivationDemandReport {
            storage: TerminalActivationStorage::Fixed,
            retained_bytes: 152,
            retained_alignment: 8,
            execution_bytes: 0,
            execution_alignment: 1,
            conservative_whole_frame_retained: false,
        }
    );

    let mut split_demand = input[0].clone();
    let TerminalActivationOrigin::TaskRuntime(runtime) = &mut split_demand.origin else {
        panic!("expected TaskRuntime origin");
    };
    runtime.storage = TerminalActivationStorage::Split;
    let split_report = check_plan(
        &split_demand,
        &identities,
        &provider(),
        TargetProfile::LinuxX64,
        &storage,
        None,
    )
    .unwrap();
    assert_eq!(
        split_report,
        ActivationDemandReport {
            storage: TerminalActivationStorage::Split,
            retained_bytes: 8,
            retained_alignment: 8,
            execution_bytes: 144,
            execution_alignment: 8,
            conservative_whole_frame_retained: true,
        }
    );
    assert!(split_report.retained_bytes < fixed_report.retained_bytes);
    assert_eq!(
        split_report.retained_bytes + split_report.execution_bytes,
        fixed_report.retained_bytes
    );

    // A non-suspending frame calling a suspending frame must reject.
    let mut bad = split_demand;
    bad.frames[2].may_suspend = true;
    let err = check_plan(
        &bad,
        &identities,
        &provider(),
        TargetProfile::LinuxX64,
        &storage,
        None,
    )
    .unwrap_err();
    assert!(err[0].message.contains("non-suspending task stack frame"));
}

#[test]
fn shared_execution_backing_rejects_worker_count_sizing_when_nested_resident_segments_exist() {
    let workers = 2;
    let chains = [
        ResidentExecutionChain {
            resident_segments: vec![4096],
        },
        // Child stepping or blocking native call keeps a nested resident segment live.
        ResidentExecutionChain {
            resident_segments: vec![4096, 2048],
        },
    ];
    let worker_count_only = workers * 4096;
    let err = validate_shared_execution_capacity(worker_count_only, workers, &chains).unwrap_err();
    assert!(err.contains("nested resident segments"), "{err}");

    let resident_sized = workers * (4096 + 2048);
    assert_eq!(
        validate_shared_execution_capacity(resident_sized, workers, &chains).unwrap(),
        resident_sized
    );
}
