// Support module projecting per-function control-flow graphs and instruction alternative declarations (`EncodedLayoutRequirements`) for branch-layout admission.

use machine_code::layout_requirements::*;
use post_allocation_machine::PostAllocationMachineProgram;
use selected_instructions::{SelectedInstructionKind as Kind, SelectedTerminator as Term};

pub fn prepare_layout_requirements(
    program: &PostAllocationMachineProgram,
) -> EncodedLayoutRequirements {
    let functions = program
        .functions
        .iter()
        .map(prepare_function_control)
        .collect();
    let alternatives = program
        .machine
        .functions()
        .iter()
        .map(|function| prepare_function_alternatives(&function))
        .collect();
    EncodedLayoutRequirements {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(&program.machine),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(
            &program.machine.selected,
        ),
        target: program.target,
        functions,
        alternatives,
    }
}
pub fn prepare_function_control(
    function: &selected_instructions::SelectedFunction,
) -> EncodedLayoutFunction {
    EncodedLayoutFunction {
        machine: function.machine,
        entry_block: function.entry_block,
        blocks: function
            .blocks
            .iter()
            .map(|block| prepare_block_control(&function.payloads, block))
            .collect(),
    }
}
pub fn prepare_block_control(
    payloads: &selected_instructions::SelectedPayloads,
    block: &selected_instructions::SelectedBlock,
) -> EncodedLayoutBlock {
    let successor =
        |selected_successor: &selected_instructions::SelectedSuccessor| EncodedLayoutSuccessor {
            psi_edge: selected_successor.psi_edge,
            block: selected_successor.block,
        };
    let instruction = prepare_row_control(
        payloads,
        selected_instructions::terminator_instruction(&block.terminator),
    );
    let terminator = match &block.terminator {
        Term::Return { .. } => EncodedLayoutTerminator::Return { instruction },
        Term::Jump {
            successor: target_successor,
            ..
        } => EncodedLayoutTerminator::Jump {
            instruction,
            successor: successor(target_successor),
        },
        Term::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => EncodedLayoutTerminator::ConditionalBranch {
            instruction,
            when_nonzero: successor(when_nonzero),
            when_zero: successor(when_zero),
        },
        Term::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchZero {
            instruction,
            when_zero: successor(when_zero),
            when_nonzero: successor(when_nonzero),
        },
        Term::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less: successor(when_less),
            when_not_less: successor(when_not_less),
        },
        Term::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less: successor(when_less),
            when_not_less: successor(when_not_less),
        },
        Term::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less: successor(when_not_less),
            when_less: successor(when_less),
        },
        Term::ConditionalBranchI64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less: successor(when_not_less),
            when_less: successor(when_less),
        },
        Term::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal: successor(when_less_or_equal),
            when_greater: successor(when_greater),
        },
        Term::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => EncodedLayoutTerminator::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater: successor(when_greater),
            when_less_or_equal: successor(when_less_or_equal),
        },
        Term::EliminateEmpty { .. }
        | Term::InvokeNoNormal { .. }
        | Term::OperationInvokeNoNormal { .. }
        | Term::OperationTrap { .. }
        | Term::Crash { .. }
        | Term::PrivilegeExit { .. }
        | Term::HostedExitProcess { .. }
        | Term::TailCall { .. } => EncodedLayoutTerminator::Stop { instruction },
    };
    EncodedLayoutBlock {
        id: block.id,
        instructions: block
            .instructions
            .iter()
            .map(|row| prepare_row_control(payloads, row))
            .collect(),
        terminator,
    }
}
pub fn prepare_row_control(
    payloads: &selected_instructions::SelectedPayloads,
    row: &selected_instructions::SelectedInstruction,
) -> EncodedLayoutRow {
    use EncodedLayoutOperation as Op;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let kind = match row.kind {
        Kind::CompareI64Zero => Op::CompareI64Zero,
        Kind::CopyI64 => Op::CopyI64,
        Kind::ConditionalBranchNonZero => Op::ConditionalBranchNonZero,
        Kind::ConditionalBranchZero => Op::ConditionalBranchZero,
        Kind::BranchIfNonZeroI64 => Op::BranchIfNonZeroI64,
        Kind::BranchIfZeroI64 => Op::BranchIfZeroI64,
        Kind::ConditionalBranchU64LessThan => Op::ConditionalBranchU64LessThan,
        Kind::ConditionalBranchI64LessThan => Op::ConditionalBranchI64LessThan,
        Kind::ConditionalBranchU64GreaterOrEqual => Op::ConditionalBranchU64GreaterOrEqual,
        Kind::ConditionalBranchI64GreaterOrEqual => Op::ConditionalBranchI64GreaterOrEqual,
        Kind::ConditionalBranchU64LessOrEqual => Op::ConditionalBranchU64LessOrEqual,
        Kind::ConditionalBranchU64GreaterThan => Op::ConditionalBranchU64GreaterThan,
        selected_instructions::selected_call_pattern!(..) => Op::Call {
            callee: row.kind.machine_callee(),
        },
        Kind::NormalizedForeignCall { boundary, ordinal } => {
            Op::NormalizedForeignCall { boundary, ordinal }
        }
        Kind::ImageAddress { reference } => Op::ImageAddress {
            reference: payloads.image(reference).expect("validated image handle"),
        },
        _ => Op::Ordinary,
    };
    EncodedLayoutRow { id: row.id, kind }
}
pub fn prepare_function_alternatives(
    function: &post_allocation_machine::PostAllocationMachineFunction,
) -> EncodedFunctionAlternatives {
    EncodedFunctionAlternatives {
        machine: function.machine,
        blocks: function
            .blocks
            .iter()
            .map(|block| EncodedBlockAlternatives {
                block: block.block,
                instructions: block
                    .instructions
                    .iter()
                    .map(|row| prepare_alternative(&row))
                    .collect(),
            })
            .collect(),
    }
}
pub fn prepare_alternative(
    row: &post_allocation_machine::PostAllocationMachineInstruction,
) -> EncodedAlternativeRequirement {
    EncodedAlternativeRequirement {
        instruction: row.instruction,
        alternative: EncodedAlternativeDeclaration::from_shared(std::sync::Arc::clone(
            row.alternative,
        )),
    }
}
