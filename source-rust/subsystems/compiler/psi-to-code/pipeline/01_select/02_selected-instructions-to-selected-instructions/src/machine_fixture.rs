//! ABI, publication and execution evidence for synthetic selected programs.
use calling_conventions::CallingPolicy;
use semantic_vocabulary::MachineId;
use std::sync::Arc;
use target::NativeTarget;

pub(crate) fn machine_contracts(
    target: NativeTarget,
    machine: MachineId,
    policy: CallingPolicy,
) -> selected_instructions::SelectedProgramContracts {
    program_contracts(target, machine, vec![machine], policy)
}

pub(crate) fn program_contracts(
    target: NativeTarget,
    entry: MachineId,
    mut machines: Vec<MachineId>,
    policy: CallingPolicy,
) -> selected_instructions::SelectedProgramContracts {
    use calling_conventions::{CallSignature, evaluate_call_plan};
    use target_vocabulary::{
        LegalizedFunctionAbi, NativeFunctionPublication, NativePublicationFacts,
    };
    use target_vocabulary::{
        NativeExecutionFacts, NativeExecutionRoots, execution_facts::ReachableCallableInvocations,
    };
    machines.sort_unstable();
    let abis: Vec<_> = machines
        .iter()
        .map(|&machine| LegalizedFunctionAbi {
            ordinary_entry: None,
            machine,
            call_plan: evaluate_call_plan(
                policy,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            entry_scalar_codecs: std::sync::Arc::from([]),
            scalar_parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: std::sync::Arc::from([]),
            assembly_hardware_entry: None,
            assembly_verbatim: false,
        })
        .collect();
    let publication = machines
        .iter()
        .map(|&machine| NativeFunctionPublication {
            machine,
            operation_count: 0,
            sites: Vec::new(),
            call_targets: Vec::new(),
            byte_literals: Vec::new(),
        })
        .collect();
    let plan = selected_instructions::test_support::placeholder_plan(1);
    let execution = NativeExecutionFacts::seal(
        NativeExecutionRoots {
            psi: plan.psi,
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
            work_schedule: plan.work_schedule,
            selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
            budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
            entry,
        },
        Arc::new(ReachableCallableInvocations {
            roots: vec![entry],
            reached_machines: machines,
            invocations: Vec::new(),
            inputs: Vec::new(),
        }),
        Vec::new(),
    )
    .unwrap();
    selected_instructions::SelectedProgramContracts::new(
        Default::default(),
        target::TargetProfile::ALL
            .into_iter()
            .find(|profile| profile.native_target() == target),
        abis.into(),
        NativePublicationFacts::seal(publication, Default::default()).unwrap(),
        Some(execution),
    )
    .unwrap()
}

pub(crate) fn native_contracts(
    target: NativeTarget,
    machine: MachineId,
) -> selected_instructions::SelectedProgramContracts {
    machine_contracts(target, machine, CallingPolicy::native_for_target(target))
}
