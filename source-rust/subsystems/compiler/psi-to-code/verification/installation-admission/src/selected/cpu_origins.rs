// Support module for installation-admission::selected: captures indirect calls,
// interrupt-unmasking operations, and constant MSR selectors from selected
// instructions while physical planning owns the instruction roster.
use machine_code::cpu_origins::*;
use selected_instructions::{RegisterOperation, SelectedInstructionKind};

pub fn capture(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> PhysicalCpuOrigins {
    let roster_len: usize = program
        .machine
        .functions
        .iter()
        .map(|function| function.instructions().count())
        .sum();
    let mut instruction_roster = Vec::with_capacity(roster_len);
    for function in &program.machine.functions {
        for row in function.instructions() {
            instruction_roster.push((function.machine, row.instruction));
        }
    }
    PhysicalCpuOrigins {
        instruction_roster,
        functions: program
            .functions
            .iter()
            .map(|function| {
                let mut result = PhysicalFunctionCpuOrigins {
                    machine: function.machine,
                    unmasks_interrupts: Vec::new(),
                    indirect_calls: Vec::new(),
                    model_specific_registers: Vec::new(),
                };
                let mut msr_sites = Vec::new();
                for instruction in function.instructions() {
                    if let Some(target) = instruction
                        .kind
                        .call_target()
                        .filter(|target| target.machine().is_none())
                    {
                        result.indirect_calls.push((instruction.id, target));
                    }
                    let SelectedInstructionKind::RegisterAccess { operation } = instruction.kind
                    else {
                        continue;
                    };
                    let access = match operation {
                        RegisterOperation::InterruptControl(
                            terminal_psi::InterruptControlKind::Enable,
                        ) => {
                            result
                                .unmasks_interrupts
                                .push(InterruptMaskChange::Enable(instruction.id));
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
                        RegisterOperation::ModelSpecificWrite
                        | RegisterOperation::ModelSpecificEntryWrite => ModelSpecificAccess::Write,
                        RegisterOperation::InterruptControl(
                            terminal_psi::InterruptControlKind::Disable,
                        )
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
                        .and_then(|g| super::expressions::Expressions::new(function, g));
                    for (instruction_id, access) in msr_sites {
                        let selector =
                            super::unique_constant_operand_row(function, instruction_id, 0)
                                .and_then(|row| match &mut values {
                                    Ok(exprs) => exprs.input(row, 0).map(|expression| {
                                        match expression.word() {
                                            super::expressions::Word::Constant(value) => {
                                                Some(*value)
                                            }
                                            super::expressions::Word::Parameter(_)
                                            | super::expressions::Word::Value(_)
                                            | super::expressions::Word::Frame(_)
                                            | super::expressions::Word::Image(_)
                                            | super::expressions::Word::RootBoundary { .. }
                                            | super::expressions::Word::Load { .. }
                                            | super::expressions::Word::Binary(..)
                                            | super::expressions::Word::Cpu { .. }
                                            | super::expressions::Word::Call(_) => None,
                                        }
                                    }),
                                    Err(err) => Err(err.clone()),
                                })
                                .map_err(|error| error.to_string());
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
            })
            .collect(),
    }
}
