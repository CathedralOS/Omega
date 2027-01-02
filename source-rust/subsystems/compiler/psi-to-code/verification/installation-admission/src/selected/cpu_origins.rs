// Support module for installation-admission::selected: captures indirect calls,
// interrupt-unmasking operations, and constant MSR selectors from selected
// instructions while physical planning owns the instruction roster.
use machine_code::cpu_origins::*;
use selected_instructions::{RegisterOperation, SelectedInstructionKind};

// Restoring IF in a checked, non-fallthrough exit transfers control out of
// the handler. A raw register effect or mismatched exit still fails closed.
pub fn terminal_privilege_exit(
    function: &selected_instructions::SelectedFunction,
    instruction: &selected_instructions::SelectedInstruction,
) -> bool {
    let SelectedInstructionKind::RegisterAccess {
        operation: RegisterOperation::PrivilegeExit(expected),
    } = instruction.kind
    else {
        return false;
    };
    function.blocks.iter().any(|block| {
        matches!(
            &block.terminator,
            selected_instructions::SelectedTerminator::PrivilegeExit { instruction: exit, kind, .. }
                if *kind == expected && exit.id == instruction.id && exit.kind == instruction.kind
        )
    })
}

pub fn capture(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> PhysicalCpuOrigins {
    let roster_len: usize = program
        .machine
        .functions()
        .iter()
        .map(|function| function.instructions().count())
        .sum();
    let mut instruction_roster = Vec::with_capacity(roster_len);
    for function in &program.machine.functions() {
        for row in function.instructions() {
            instruction_roster.push((function.machine, row.instruction));
        }
    }
    PhysicalCpuOrigins {
        instruction_roster,
        functions: program.functions.iter().map(capture_function).collect(),
    }
}

pub fn capture_function(
    function: &selected_instructions::SelectedFunction,
) -> PhysicalFunctionCpuOrigins {
    let mut result = PhysicalFunctionCpuOrigins {
        machine: function.machine,
        unmasks_interrupts: Vec::new(),
        indirect_calls: Vec::new(),
        model_specific_registers: Vec::new(),
    };
    let mut msr_sites = Vec::new();
    for instruction in function.instructions_and_terminators() {
        if let Some(target) = instruction
            .kind
            .call_target()
            .filter(|target| target.machine().is_none())
        {
            result.indirect_calls.push((instruction.id, target));
        }
        let SelectedInstructionKind::RegisterAccess { operation } = instruction.kind else {
            continue;
        };
        let access = match operation {
            RegisterOperation::InterruptControl(terminal_psi::InterruptControlKind::Enable) => {
                result
                    .unmasks_interrupts
                    .push(InterruptMaskChange::Enable(instruction.id));
                continue;
            }
            RegisterOperation::PrivilegeExit(_)
                if terminal_privilege_exit(function, instruction) =>
            {
                continue;
            }
            RegisterOperation::SystemWrite(terminal_psi::SystemRegister::Rflags)
            | RegisterOperation::PrivilegeExit(_) => {
                result
                    .unmasks_interrupts
                    .push(InterruptMaskChange::RestoreUnknownFlags(instruction.id));
                continue;
            }
            RegisterOperation::ModelSpecificRead => ModelSpecificAccess::Read,
            RegisterOperation::ModelSpecificWrite | RegisterOperation::ModelSpecificEntryWrite => {
                ModelSpecificAccess::Write
            }
            RegisterOperation::InterruptControl(terminal_psi::InterruptControlKind::Disable)
            | RegisterOperation::SystemWrite(
                terminal_psi::SystemRegister::Control(_)
                | terminal_psi::SystemRegister::SctlrEl1
                | terminal_psi::SystemRegister::TcrEl1
                | terminal_psi::SystemRegister::Ttbr0El1
                | terminal_psi::SystemRegister::Ttbr1El1
                | terminal_psi::SystemRegister::MairEl1
                | terminal_psi::SystemRegister::VbarEl1
                | terminal_psi::SystemRegister::TpidrEl1
                | terminal_psi::SystemRegister::EsrEl1
                | terminal_psi::SystemRegister::FarEl1,
            )
            | RegisterOperation::CpuPause
            | RegisterOperation::CpuNop
            | RegisterOperation::Aarch64ReadDit
            | RegisterOperation::Aarch64EnableDit
            | RegisterOperation::Aarch64RestoreDit
            | RegisterOperation::Aarch64SpeculationBarrier
            | RegisterOperation::PrefetchRead { .. }
            | RegisterOperation::ProcessorHalt
            | RegisterOperation::SwapGsBase
            | RegisterOperation::MemoryFence(_)
            | RegisterOperation::SystemRead(_)
            | RegisterOperation::PortRead
            | RegisterOperation::PortWrite
            | RegisterOperation::PortRead16
            | RegisterOperation::PortWrite16
            | RegisterOperation::PortRead32
            | RegisterOperation::PortWrite32
            | RegisterOperation::TimeStampCounterRead
            | RegisterOperation::CpuFeatureProbe(_)
            | RegisterOperation::GlobalDescriptorTable(_)
            | RegisterOperation::TaskRegisterActivate
            | RegisterOperation::TaskRegisterRead
            | RegisterOperation::SegmentReload(_)
            | RegisterOperation::SegmentRead(_)
            | RegisterOperation::FxState(_)
            | RegisterOperation::SoftwareInterrupt(_) => continue,
        };
        msr_sites.push((instruction.id, access));
    }
    if !msr_sites.is_empty() {
        result.model_specific_registers.reserve(msr_sites.len());
        let graph = super::control::Graph::new(function);
        let mut values = graph
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|control_graph| {
                super::expressions::Expressions::new(function, control_graph)
            });
        for (instruction_id, access) in msr_sites {
            let selector = super::unique_constant_operand_row(function, instruction_id, 0)
                .and_then(|row| match &mut values {
                    Ok(exprs) => exprs
                        .input(row, 0)
                        .map(|expression| match expression.word() {
                            super::expressions::Word::Constant(value) => Some(*value),
                            super::expressions::Word::Parameter(_)
                            | super::expressions::Word::Value(_)
                            | super::expressions::Word::Frame(_)
                            | super::expressions::Word::Image(_)
                            | super::expressions::Word::RootBoundary { .. }
                            | super::expressions::Word::Load { .. }
                            | super::expressions::Word::Binary(..)
                            | super::expressions::Word::Cpu { .. }
                            | super::expressions::Word::Call(_) => None,
                        }),
                    Err(error) => Err(error.clone()),
                })
                .map_err(|error| error.to_string().into());
            result
                .model_specific_registers
                .push(ModelSpecificRegisterSource {
                    instruction: instruction_id,
                    access,
                    selector,
                });
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterConstraintFamily, RegisterConstraintKey};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedCallTarget, SelectedFunction,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionProvenance,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, CallableContractId, EdgeId, MachineId, OperationId};

    fn make_instruction(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey {
                family: RegisterConstraintFamily::Instruction,
                variant: 0,
            },
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![OperationId::new(1).unwrap()],
                    ..Default::default()
                },
            ),
        }
    }

    fn make_function(blocks: Vec<SelectedBlock>) -> SelectedFunction {
        SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        }
    }

    #[test]
    fn distinguishes_terminal_privilege_exit_from_unmasking_inside_the_handler() {
        let privilege_exit_id = SelectedInstructionId(10);
        let tail_call_indirect_id = SelectedInstructionId(20);
        let tail_call_direct_id = SelectedInstructionId(30);
        let invoke_no_normal_indirect_id = SelectedInstructionId(40);
        let callable_target = SelectedCallTarget::Callable {
            contract: CallableContractId::new(3).unwrap(),
        };
        let direct_target = SelectedCallTarget::Machine(MachineId::new(2).unwrap());

        let function = make_function(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![make_instruction(
                    9,
                    SelectedInstructionKind::RegisterAccess {
                        operation: RegisterOperation::PrivilegeExit(
                            terminal_psi::PrivilegeExitKind::InterruptReturn,
                        ),
                    },
                )],
                terminator: SelectedTerminator::PrivilegeExit {
                    instruction: make_instruction(
                        privilege_exit_id.0,
                        SelectedInstructionKind::RegisterAccess {
                            operation: RegisterOperation::PrivilegeExit(
                                terminal_psi::PrivilegeExitKind::InterruptReturn,
                            ),
                        },
                    ),
                    psi_edge: EdgeId::new(1).unwrap(),
                    kind: terminal_psi::PrivilegeExitKind::InterruptReturn,
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::TailCall {
                    instruction: make_instruction(
                        tail_call_indirect_id.0,
                        SelectedInstructionKind::TailCall {
                            target: callable_target,
                        },
                    ),
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::TailCall {
                    instruction: make_instruction(
                        tail_call_direct_id.0,
                        SelectedInstructionKind::TailCall {
                            target: direct_target,
                        },
                    ),
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::InvokeNoNormal {
                    instruction: make_instruction(
                        invoke_no_normal_indirect_id.0,
                        SelectedInstructionKind::InvokeNoNormal {
                            target: callable_target,
                        },
                    ),
                    psi_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]);

        let observed = capture_function(&function);
        assert_eq!(
            observed.unmasks_interrupts,
            vec![InterruptMaskChange::RestoreUnknownFlags(
                SelectedInstructionId(9)
            )]
        );
        assert_eq!(
            observed.indirect_calls,
            vec![
                (tail_call_indirect_id, callable_target),
                (invoke_no_normal_indirect_id, callable_target),
            ]
        );
    }
}
