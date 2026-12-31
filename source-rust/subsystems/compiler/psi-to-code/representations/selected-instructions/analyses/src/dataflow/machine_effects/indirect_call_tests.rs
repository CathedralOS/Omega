// Unit tests for indirect-call and suspension-crossing machine effects, operand validation, and forged-receipt rejection.

use std::sync::Arc;

use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
use selected_instructions::{
    MachineEncodedControlEffect, MachineEncodedMemoryEffect, MachineEncodedTrapBehavior,
    MachineMemoryEffect, MachineTrapBehavior, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedCallContract, SelectedCallTarget, SelectedFunction, SelectedFunctionContracts,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan,
    SelectedInstructionProvenance, SelectedOperand, SelectedProgram, SelectedProgramContracts,
    SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, CallableContractId, EdgeId, MachineId, OperationId, ValueId, WorkScheduleIdentity,
};
use target::NativeTarget;
use target_vocabulary::AbstractCallTarget;

use super::{MachineEffectError, prepared_machine_effect_catalog};

pub(crate) fn selected_call(
    environment: &ValidatedTargetRegisterEnvironment,
    target: NativeTarget,
    callee: AbstractCallTarget,
) -> SelectedProgram {
    let keys = environment.allocation_constraint_keys();
    let base = register_model::find_register_constraint(
        &environment.constraints().catalog().constraints,
        keys.call_unit[0],
    )
    .unwrap();
    assert!(base.operands.is_empty());
    let constraint = if callee.selector().is_some() {
        selected_instructions::calls::dynamic::instantiate_constraint(base, environment.physical())
            .unwrap()
    } else {
        base.clone()
    };
    let instruction =
        |id, kind, row: &register_model::RegisterInstructionConstraint| SelectedInstruction {
            id,
            kind,
            constraint: row.key,
            operands: (row
                .operands
                .iter()
                .map(|operand| SelectedOperand {
                    operand: operand.operand,
                    virtual_register: VirtualRegisterId(u32::from(operand.operand)),
                    access: operand.access,
                    class: operand.class,
                    fixed_view: operand.fixed_view,
                    tied_to: operand.tied_to,
                    early_clobber: operand.early_clobber,
                })
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
    let call_id = SelectedInstructionId(0);
    let call = instruction(
        call_id,
        SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::from_native(callee),
        },
        &constraint,
    );
    let return_constraint = register_model::find_register_constraint(
        &environment.constraints().catalog().constraints,
        keys.return_unit,
    )
    .unwrap();
    assert!(return_constraint.operands.is_empty());
    let machine = MachineId::new(1).unwrap();
    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine,
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![SelectedCallContract {
                instruction: call_id,
                owner: target_vocabulary::CallSiteOwner::Operation(OperationId::new(1).unwrap()),
                call: std::sync::Arc::new(target_vocabulary::LegalizedScalarCall {
                    suspension_crossing: None,
                    descriptor_origins: Default::default(),
                    access_bindings: Default::default(),
                    source: target_vocabulary::NativeCallOrigin::Authored,
                    target: callee,
                    call_plan: calling_conventions::evaluate_call_plan(
                        calling_conventions::CallingPolicy::native_for_target(target),
                        &calling_conventions::CallSignature::default(),
                    )
                    .unwrap(),
                    arguments: Default::default(),
                    result_placement: None,
                    structural_result: None,
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                }),
                effect: operation_evidence::provenance::EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: std::sync::Arc::from([]),
                inline_path: Default::default(),
            }],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: constraint
                .operands
                .iter()
                .map(|operand| VirtualRegister {
                    id: VirtualRegisterId(u32::from(operand.operand)),
                    scalar_type: callee.operand_type().unwrap(),
                    class: operand.class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: callee.selector().unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
                .collect(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![call],
            terminator: SelectedTerminator::Return {
                instruction: instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::ReturnUnit,
                    return_constraint,
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };
    let work_schedule = WorkScheduleIdentity::new(1).unwrap();
    let plan = SelectedInstructionPlan {
        contracts: Arc::new(SelectedProgramContracts::default()),
        psi: terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
        },
        work_schedule,
        target,
        entry: machine,
        functions: vec![function].into(),
    };
    SelectedProgram {
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
        work_schedule,
    }
}

fn analyze(
    selected: &SelectedProgram,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<super::ValidatedPreAllocationMachineEffects, MachineEffectError> {
    let catalog =
        prepared_machine_effect_catalog(selected.plan.target, environment.constraints()).unwrap();
    super::analyze_pre_allocation_machine_effects(
        selected,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        &catalog,
    )
}

fn changed(
    selected: &SelectedProgram,
    change: impl FnOnce(&mut SelectedFunction),
) -> SelectedProgram {
    let mut selected = selected.clone();
    let plan = Arc::make_mut(&mut selected.plan);
    change(&mut plan.functions[0]);
    selected
}

fn indirect_targets() -> [AbstractCallTarget; 1] {
    [AbstractCallTarget::Callable {
        callee: ValueId::new(1).unwrap(),
        contract: CallableContractId::new(1).unwrap(),
    }]
}

#[test]
fn suspending_callable_keeps_execution_owner_separate_from_selected_code() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::macos_arm64(),
        NativeTarget::linux_arm64(),
        NativeTarget::windows_arm64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        let callee = indirect_targets()[0];
        let original = selected_call(&environment, target, callee);
        let view =
            selected_instructions::calls::private_inputs::execution_owner(environment.physical())
                .unwrap();
        let owner = VirtualRegisterId(1);
        let marked = changed(&original, |function| {
            std::sync::Arc::make_mut(&mut function.calls[0].call).suspension_crossing =
                semantic_vocabulary::SuspensionCrossingId::new(1);
            function.virtual_registers.push(VirtualRegister {
                id: owner,
                class: view.class,
                origin: VirtualRegisterOrigin::ActivationOwner,
                entry_fixed_view: Some(view.id),
                definition_site: None,
                scalar_type: target_vocabulary::selector_carrier_type(),
            });
            let mut operand = function.blocks[0].instructions[0].operands[0];
            operand.operand = 1;
            operand.virtual_register = owner;
            operand.fixed_view = Some(view.id);
            function.blocks[0].instructions[0].operands.push(operand);
        });
        let effects = analyze(&marked, &environment).unwrap();
        let call = &effects.plan().functions[0].blocks[0].instructions[0];
        assert!(call.alternatives.iter().all(|alternative| {
            alternative.encoded.external_operand_reads == [0, 1]
                && alternative.encoded.memory
                    == MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: 8,
                    }
        }));
        let forged = changed(&marked, |function| {
            function.blocks[0].instructions[0].operands[1].virtual_register = VirtualRegisterId(0);
        });
        assert!(analyze(&forged, &environment).is_err());
        let missing = changed(&marked, |function| {
            function.blocks[0].instructions[0].operands.pop();
        });
        assert!(analyze(&missing, &environment).is_err());
    }
}

#[test]
fn indirect_calls_retain_selector_and_pointer_effects() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        for callee in indirect_targets() {
            let selected = selected_call(&environment, target, callee);
            let effects = analyze(&selected, &environment).unwrap();
            let call = &effects.plan().functions[0].blocks[0].instructions[0];
            assert_eq!(call.memory, MachineMemoryEffect::ReadPointerV1);
            assert_eq!(call.trap, MachineTrapBehavior::MayArchitecturalFaultV1);
            assert!(!call.alternatives.is_empty());
            for alternative in call.alternatives.iter() {
                assert_eq!(
                    alternative.encoded.memory,
                    MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: 8,
                    }
                );
                assert_eq!(
                    alternative.encoded.control,
                    MachineEncodedControlEffect::IndirectTableCallOrTrapV1
                );
                assert_eq!(
                    alternative.encoded.trap,
                    MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                );
                assert_eq!(alternative.encoded.external_operand_reads, vec![0]);
            }
        }
        let ordinary = selected_call(
            &environment,
            target,
            AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
        );
        let effects = analyze(&ordinary, &environment).unwrap();
        let call = &effects.plan().functions[0].blocks[0].instructions[0];
        assert_eq!(call.memory, MachineMemoryEffect::NoneV1);
        assert!(
            ordinary.plan.functions[0].blocks[0].instructions[0]
                .operands
                .is_empty()
        );
        assert!(call.alternatives.iter().all(|alternative| {
            alternative.encoded.control != MachineEncodedControlEffect::IndirectTableCallOrTrapV1
        }));
    }
}

#[test]
fn indirect_calls_refuse_inexact_selector_receipt_and_register_effects() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        for callee in indirect_targets() {
            let selected = selected_call(&environment, target, callee);
            let missing_selector = changed(&selected, |function| {
                function.blocks[0].instructions[0].operands.clear();
            });
            let wrong_selector = changed(&selected, |function| {
                function.blocks[0].instructions[0].operands[0].fixed_view = None;
            });
            let register_missing = changed(&selected, |function| {
                function.virtual_registers.clear();
            });
            let register_renumbered = changed(&selected, |function| {
                function.virtual_registers[0].id = VirtualRegisterId(7);
            });
            let instruction = &selected.plan.functions[0].blocks[0].instructions[0];
            let fixed_view = instruction.operands[0].fixed_view.unwrap();
            for (invalid, reason) in [
                (
                    missing_selector,
                    "operand count is 0, expected 1".to_owned(),
                ),
                (
                    wrong_selector,
                    format!(
                        "operand 0 fixed register view: expected Some({fixed_view:?}), found None"
                    ),
                ),
                (
                    register_missing,
                    "operand 0 refers to missing virtual register 0".to_owned(),
                ),
                (
                    register_renumbered,
                    "operand 0 virtual register ID: expected 0, found 7".to_owned(),
                ),
            ] {
                let error = analyze(&invalid, &environment).unwrap_err();
                let report = super::MachineEffectStageError::Analysis(error.clone()).to_string();
                assert!(report.contains(&reason), "{report}");
                assert_eq!(
                    error,
                    MachineEffectError::ConstraintOperandMismatch {
                        machine: selected.plan.functions[0].machine,
                        instruction: instruction.id,
                        semantic: super::machine_semantic_kind(instruction.kind),
                        constraint: instruction.constraint,
                        detail: std::sync::Arc::from(reason),
                    }
                );
            }
            let missing_receipt = changed(&selected, |function| function.calls.clear());
            let duplicate_receipt = changed(&selected, |function| {
                let record = function.calls[0].clone();
                function.calls.push(record);
            });
            let wrong_receipt = changed(&selected, |function| {
                std::sync::Arc::make_mut(&mut function.calls[0].call).target =
                    AbstractCallTarget::Machine(MachineId::new(2).unwrap());
            });
            let missing_effects = changed(&selected, |function| {
                let call = &mut function.blocks[0].instructions[0];
                assert!(!call.clobbers.is_empty());
                call.clobbers.clear();
            });
            for invalid in [
                missing_receipt,
                duplicate_receipt,
                wrong_receipt,
                missing_effects,
            ] {
                assert!(matches!(
                    analyze(&invalid, &environment),
                    Err(MachineEffectError::ConstraintEffectMismatch {
                        instruction: SelectedInstructionId(0)
                    })
                ));
            }
        }
    }
}
