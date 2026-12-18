// Support tests verifying that `FixedViewCopyPlan` equality compares both source and transformed selected programs.

use super::{FixedViewCopy, FixedViewCopyDestination, FixedViewCopyPlan, FixedViewCopyPolicy};
use ::selected_instructions::{
    LiveRangePoint, LivenessPosition, SelectedBlockId, SelectedInstructionId,
    SelectedInstructionPlan, VirtualFixedConstraintSite, VirtualRegisterId,
    test_support::placeholder_plan,
};
use operation_evidence::provenance::ValueDefinitionSite;
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    RegisterConstraintFamily, RegisterConstraintKey, RegisterOperandAccess, RegisterViewId,
    TargetRegisterEnvironmentIdentity,
};
use semantic_vocabulary::{MachineId, ValueId, WorkScheduleIdentity};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

fn fixed_view_copy_plan() -> FixedViewCopyPlan {
    FixedViewCopyPlan {
        source_selected: placeholder_plan(1),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
        allocator_availability: crate::AllocatorAvailabilityIdentity::from_bytes([5; 32]),
        policy: FixedViewCopyPolicy::LeafLocalBeforeFixedUseV1,
        budget: OptimizationWorkBudget::new(10, 10, 10, 10, 10).unwrap(),
        usage: OptimizationWorkUsage {
            rule_evaluations: 1,
            candidates: 2,
            validation_steps: 3,
            commits: 4,
            iterations: 1,
        },
        copies: vec![FixedViewCopy {
            function: 0,
            machine: MachineId::new(1).unwrap(),
            source_virtual_register: VirtualRegisterId(1),
            source_value: ValueId::new(2).unwrap(),
            source_definition_site: ValueDefinitionSite::FunctionParameter(1),
            from_view: RegisterViewId(3),
            to_view: RegisterViewId(7),
            insertion_block: SelectedBlockId(8),
            before_instruction: SelectedInstructionId(6),
            destinations: vec![
                FixedViewCopyDestination {
                    site: VirtualFixedConstraintSite::Operand {
                        position: LivenessPosition(4),
                        point: LiveRangePoint(5),
                        instruction: SelectedInstructionId(6),
                        operand: 0,
                        access: RegisterOperandAccess::Use,
                    },
                    block: SelectedBlockId(8),
                    view: RegisterViewId(7),
                },
                FixedViewCopyDestination {
                    site: VirtualFixedConstraintSite::Operand {
                        position: LivenessPosition(9),
                        point: LiveRangePoint(10),
                        instruction: SelectedInstructionId(11),
                        operand: 0,
                        access: RegisterOperandAccess::Use,
                    },
                    block: SelectedBlockId(12),
                    view: RegisterViewId(7),
                },
            ],
            copy_instruction: SelectedInstructionId(9),
            result_virtual_register: VirtualRegisterId(10),
            copy_constraint: RegisterConstraintKey {
                family: RegisterConstraintFamily::Instruction,
                variant: 11,
            },
        }],
        transformed: SelectedInstructionPlan {
            contracts: Default::default(),
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([12; 32]),
            },
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            target: target::NativeTarget::linux_x64(),
            entry: MachineId::new(1).unwrap(),
            functions: Default::default(),
        }
        .into(),
    }
}

#[test]
fn fixed_view_copy_plans_compare_their_source_and_transformed_programs() {
    let baseline = fixed_view_copy_plan();
    let mut changed = fixed_view_copy_plan();
    changed.source_selected = placeholder_plan(2);
    assert_ne!(baseline, changed);
    let mut changed = fixed_view_copy_plan();
    std::sync::Arc::make_mut(&mut changed.transformed).entry = MachineId::new(2).unwrap();
    assert_ne!(baseline, changed);
}
