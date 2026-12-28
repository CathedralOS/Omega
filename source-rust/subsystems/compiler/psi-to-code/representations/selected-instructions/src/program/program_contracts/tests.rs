// Unit tests for `SelectedProgramContracts` roster validation, identity commitments, feature flags, and external-entry exclusions.

use super::*;
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId, WidthParameter};
use target_vocabulary::{ScalarAbiValue, ScalarFunctionAbi};

fn abi() -> LegalizedFunctionAbi {
    let call_plan = evaluate_call_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap();
    let scalar_parameters = vec![ScalarAbiValue {
        value: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        placement: call_plan.parameters[0].clone(),
    }];
    LegalizedFunctionAbi {
        ordinary_entry: None,
        assembly_return: None,
        assembly_register_versions: std::sync::Arc::from([]),
        assembly_hardware_entry: None,
        assembly_verbatim: false,
        machine: MachineId::new(1).unwrap(),
        call_plan: call_plan.clone(),
        entry_scalar_codecs: std::sync::Arc::from([Some(0)]),
        scalar_parameters: scalar_parameters.clone().into(),
        structural_parameters: std::sync::Arc::from([]),
        scalar: Some(ScalarFunctionAbi {
            call_plan,
            parameters: scalar_parameters,
            result: None,
        }),
        mixed_structural_scalar: None,
    }
}

fn publication(machine: MachineId) -> target_vocabulary::NativePublicationFacts {
    target_vocabulary::NativePublicationFacts::seal(
        vec![target_vocabulary::NativeFunctionPublication {
            call_targets: Vec::new(),
            machine,
            operation_count: 0,
            sites: Vec::new(),
            byte_literals: Vec::new(),
        }],
        Default::default(),
    )
    .unwrap()
}

// This metadata-only fixture declares one entry and no calls; it grants no
// source admission or executable authority.
fn execution(entry: MachineId) -> Option<target_vocabulary::NativeExecutionFacts> {
    Some(
        target_vocabulary::NativeExecutionFacts::seal(
            target_vocabulary::NativeExecutionRoots {
                psi: terminal_psi::TerminalPsiIdentity {
                    program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
                    vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                },
                optimization_unit:
                    optimization_core::OptimizationUnitIdentity::from_canonical_bytes(
                        b"metadata fixture unit",
                    ),
                work_schedule: semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap(),
                selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
                budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1)
                    .unwrap(),
                entry,
            },
            Arc::new(
                target_vocabulary::execution_facts::ReachableCallableInvocations {
                    roots: vec![entry],
                    reached_machines: vec![entry],
                    invocations: Vec::new(),
                    inputs: Vec::new(),
                },
            ),
            Vec::new(),
        )
        .unwrap(),
    )
}

#[test]
fn publication_contracts_share_the_roster_and_bind_every_field() {
    let rows: Arc<[LegalizedFunctionAbi]> = Arc::from([abi()]);
    let original = SelectedProgramContracts::new(
        Default::default(),
        Some(TargetProfile::WindowsX64),
        Arc::clone(&rows),
        publication(rows[0].machine),
        execution(rows[0].machine),
    )
    .unwrap();
    assert!(Arc::ptr_eq(original.function_abis(), &rows));
    assert_eq!(original.function_abi(rows[0].machine), Some(&rows[0]));
    let identity = original.identity_bytes();
    let profile = SelectedProgramContracts::new(
        Default::default(),
        Some(TargetProfile::UefiX64),
        Arc::clone(&rows),
        publication(rows[0].machine),
        execution(rows[0].machine),
    )
    .unwrap();
    assert_ne!(identity, profile.identity_bytes());
    let mut changed = abi();
    changed.machine = MachineId::new(2).unwrap();
    let abi = SelectedProgramContracts::new(
        Default::default(),
        Some(TargetProfile::WindowsX64),
        Arc::from([changed]),
        publication(MachineId::new(2).unwrap()),
        execution(MachineId::new(2).unwrap()),
    )
    .unwrap();
    assert_ne!(identity, abi.identity_bytes());
    let mut context = original.clone();
    let old = context.execution.as_ref().unwrap();
    let mut roots = old.roots();
    roots.selection = optimization_core::OptimizationSelectionIdentity::from_bytes([4; 32]);
    context.execution = Some(
        target_vocabulary::NativeExecutionFacts::seal(
            roots,
            Arc::new(old.callable_invocations().clone()),
            old.entry_callable_invocations().to_vec(),
        )
        .unwrap(),
    );
    assert_ne!(identity, context.identity_bytes());
    let mut geometry = original;
    geometry.borrowed_storage_layouts = runtime_abi::NativeBorrowedStorageLayouts::seal(vec![
        runtime_abi::NativeBorrowedStorageLayout::new(
            semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            8,
            8,
            [],
            [],
            [],
        ),
    ])
    .unwrap();
    assert_ne!(identity, geometry.identity_bytes());
}

#[test]
fn publication_contracts_refuse_duplicate_and_unclosed_abi_rows() {
    assert_eq!(
        SelectedProgramContracts::new(
            Default::default(),
            None,
            Arc::from([abi(), abi()]),
            Default::default(),
            None,
        )
        .unwrap_err(),
        "function ABI rows are unordered or repeated"
    );
    let mut unclosed = abi();
    let mut scalar_parameters = unclosed.scalar_parameters.to_vec();
    scalar_parameters[0].scalar_type = ScalarType::Integer(IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: unclosed.machine,
            value: ValueId::new(2).unwrap(),
        },
    ));
    unclosed.scalar_parameters = Arc::from(scalar_parameters);
    assert_eq!(
        SelectedProgramContracts::new(
            Default::default(),
            None,
            Arc::from([unclosed]),
            publication(MachineId::new(1).unwrap()),
            None,
        )
        .unwrap_err(),
        "function ABI contains an unclosed scalar type"
    );
}

#[test]
fn a_nonempty_abi_roster_cannot_omit_the_prepared_execution_context() {
    let row = abi();
    assert_eq!(
        SelectedProgramContracts::new(
            Default::default(),
            None,
            Arc::from([row.clone()]),
            publication(row.machine),
            None
        )
        .unwrap_err(),
        "execution context differs from the function ABI roster"
    );
    let entry = MachineId::new(2).unwrap();
    assert_eq!(
        SelectedProgramContracts::new(
            Default::default(),
            None,
            Arc::from([row.clone()]),
            publication(row.machine),
            execution(entry)
        )
        .unwrap_err(),
        "execution context entry has no current function ABI"
    );
}

#[test]
fn default_contracts_share_empty_roster_and_match_new_identity() {
    let first = SelectedProgramContracts::default();
    let second = SelectedProgramContracts::default();
    assert!(Arc::ptr_eq(first.function_abis(), second.function_abis()));
    let constructed = SelectedProgramContracts::new(
        Default::default(),
        None,
        Arc::from([]),
        Default::default(),
        None,
    )
    .unwrap();
    assert_eq!(first, constructed);
    assert_eq!(first.identity_bytes(), constructed.identity_bytes());
    let without_vectors = first.clone().with_opportunistic_vector_registers(false);
    assert!(!without_vectors.allows_opportunistic_vector_registers());
    assert_ne!(first.identity_bytes(), without_vectors.identity_bytes());
    assert!(!first.allows_auto_vectorization());
    let enabled = first.clone().with_auto_vectorization(true);
    assert!(enabled.allows_auto_vectorization());
    assert_ne!(first.identity_bytes(), enabled.identity_bytes());
    assert!(
        !without_vectors
            .with_auto_vectorization(true)
            .allows_auto_vectorization()
    );
}

#[test]
fn external_roots_are_mandatory_and_additional_exclusions_are_canonical() {
    let first = abi();
    let mut helper = abi();
    helper.machine = MachineId::new(2).unwrap();
    let entry = first.machine;
    let direct = helper.machine;
    let functions = [entry, direct].map(|machine| publication(machine).functions()[0].clone());
    let original = SelectedProgramContracts::new(
        Default::default(),
        Some(TargetProfile::WindowsX64),
        Arc::from([first, helper]),
        target_vocabulary::NativePublicationFacts::seal(functions.into(), Default::default())
            .unwrap(),
        execution(entry),
    )
    .unwrap();
    let summary = terminal_psi::execution::callable_reach::ReachableCallableInvocations {
        roots: Vec::new(),
        reached_machines: Vec::new(),
        invocations: Vec::new(),
        inputs: Vec::new(),
    };
    assert!(
        SelectedProgramContracts::default()
            .with_entry_exclusions(vec![], &summary)
            .requires_entry_integer_normalization(direct)
    );
    assert!(original.requires_entry_integer_normalization(direct));
    let closed = original.clone().with_entry_exclusions(vec![], &summary);
    assert!(closed.requires_entry_integer_normalization(entry));
    assert!(!closed.requires_entry_integer_normalization(direct));
    assert!(closed.requires_entry_integer_normalization(MachineId::new(3).unwrap()));
    assert_ne!(original.identity_bytes(), closed.identity_bytes());
    let external = original
        .clone()
        .with_entry_exclusions(vec![direct, entry, direct], &summary);
    assert!(external.requires_entry_integer_normalization(direct));
    assert_ne!(closed.identity_bytes(), external.identity_bytes());
    assert_eq!(
        external,
        closed.with_entry_exclusions(vec![direct], &summary)
    );
    assert_eq!(
        external,
        external.clone().with_entry_exclusions(vec![], &summary)
    );
}

#[test]
fn specialized_clones_extend_abi_and_publication_rosters_and_map_back_to_original() {
    let entry = MachineId::new(1).unwrap();
    let helper = MachineId::new(2).unwrap();
    let clone = MachineId::new(3).unwrap();
    let mut helper_abi = abi();
    helper_abi.machine = helper;
    let original = SelectedProgramContracts::new(
        Default::default(),
        Some(TargetProfile::WindowsX64),
        Arc::from([abi(), helper_abi]),
        target_vocabulary::NativePublicationFacts::seal(
            vec![
                target_vocabulary::NativeFunctionPublication {
                    call_targets: Vec::new(),
                    machine: entry,
                    operation_count: 0,
                    sites: Vec::new(),
                    byte_literals: Vec::new(),
                },
                target_vocabulary::NativeFunctionPublication {
                    call_targets: Vec::new(),
                    machine: helper,
                    operation_count: 0,
                    sites: Vec::new(),
                    byte_literals: Vec::new(),
                },
            ],
            Default::default(),
        )
        .unwrap(),
        execution(entry),
    )
    .unwrap();

    let updated = original
        .with_specialized_clones(vec![SpecializedCalleeRecord {
            clone,
            original: helper,
        }])
        .unwrap();
    assert_eq!(updated.original_machine(clone), helper);
    assert_eq!(updated.original_machine(helper), helper);
    assert!(updated.function_abi(clone).is_some());
    assert!(updated.publication().function(clone).is_some());
    assert_ne!(original.identity_bytes(), updated.identity_bytes());

    // Fail closed on duplicate or colliding clone IDs.
    assert!(
        updated
            .with_specialized_clones(vec![SpecializedCalleeRecord {
                clone,
                original: helper,
            }])
            .is_err()
    );
    assert!(
        original
            .with_specialized_clones(vec![SpecializedCalleeRecord {
                clone: helper,
                original: helper,
            }])
            .is_err()
    );
}

#[test]
fn microarch_profile_binds_contract_identity_and_survives_clones() {
    let entry = MachineId::new(1).unwrap();
    let helper = MachineId::new(2).unwrap();
    let clone = MachineId::new(3).unwrap();
    let mut helper_abi = abi();
    helper_abi.machine = helper;
    let base = SelectedProgramContracts::new(
        Default::default(),
        Some(TargetProfile::WindowsX64),
        Arc::from([abi(), helper_abi]),
        target_vocabulary::NativePublicationFacts::seal(
            vec![
                target_vocabulary::NativeFunctionPublication {
                    call_targets: Vec::new(),
                    machine: entry,
                    operation_count: 0,
                    sites: Vec::new(),
                    byte_literals: Vec::new(),
                },
                target_vocabulary::NativeFunctionPublication {
                    call_targets: Vec::new(),
                    machine: helper,
                    operation_count: 0,
                    sites: Vec::new(),
                    byte_literals: Vec::new(),
                },
            ],
            Default::default(),
        )
        .unwrap(),
        execution(entry),
    )
    .unwrap();
    assert_eq!(base.microarch_profile(), None);
    assert_eq!(
        base.effective_microarch_profile(target::NativeTarget::windows_x64()),
        target::MicroarchProfile::X86_64Zen4
    );

    let skylake = base
        .clone()
        .with_microarch_profile(target::MicroarchProfile::X86_64Skylake);
    assert_eq!(
        skylake.microarch_profile(),
        Some(target::MicroarchProfile::X86_64Skylake)
    );
    assert_eq!(
        skylake.effective_microarch_profile(target::NativeTarget::windows_x64()),
        target::MicroarchProfile::X86_64Skylake
    );
    // Cross-architecture request falls back to target default safely.
    assert_eq!(
        skylake.effective_microarch_profile(target::NativeTarget::macos_arm64()),
        target::MicroarchProfile::AppleM4
    );
    assert_ne!(base.identity_bytes(), skylake.identity_bytes());

    let cloned = skylake
        .with_specialized_clones(vec![SpecializedCalleeRecord {
            clone,
            original: helper,
        }])
        .unwrap();
    assert_eq!(
        cloned.microarch_profile(),
        Some(target::MicroarchProfile::X86_64Skylake)
    );

    let pgo = optimization_core::PgoProfile::parse("1 0 1 5000\n").unwrap();
    let with_pgo = skylake.clone().with_pgo_profile(pgo.clone());
    assert!(!with_pgo.pgo_profile().is_empty());
    assert_eq!(with_pgo.pgo_profile().edge_count_raw(1, 0, 1), Some(5000));
    assert_ne!(skylake.identity_bytes(), with_pgo.identity_bytes());
    let cloned_pgo = with_pgo
        .with_specialized_clones(vec![SpecializedCalleeRecord {
            clone,
            original: helper,
        }])
        .unwrap();
    assert_eq!(cloned_pgo.pgo_profile(), &pgo);
}
