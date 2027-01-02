// Maps x86-64 system, privileged, segment, port, MSR, and control-register operations to machine effects and size bounds.

use crate::register_model::units_of;
use register_model::RegisterConstraintKey;
use selected_instructions::ControlRegister;
use selected_instructions::FxStateOperation;
use selected_instructions::GlobalDescriptorTableOperation as DescriptorOperation;
use selected_instructions::InterruptControlKind;
use selected_instructions::MachineAlternativeFamily as Family;
use selected_instructions::MachineBarrier;
use selected_instructions::MachineEffectDeclaration;
use selected_instructions::MachineEncodedControlEffect;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineEncodedMemoryEffect;
use selected_instructions::MachineEncodedStackEffect;
use selected_instructions::MachineEncodedTrapBehavior;
use selected_instructions::MachineMemoryEffect;
use selected_instructions::MachineSemanticKind as Semantic;
use selected_instructions::MachineSizeKnowledge;
use selected_instructions::MachineTrapBehavior;
use selected_instructions::MemoryFenceKind;
use selected_instructions::PrivilegeExitKind;
use selected_instructions::RegisterOperation as Operation;
use selected_instructions::RegisterTargetApplicability;
use selected_instructions::SegmentRegister;
use selected_instructions::SegmentReload;
use selected_instructions::SystemRegister;

pub fn semantic(operation: Operation) -> Option<Semantic> {
    Some(match operation {
        Operation::SystemRead(SystemRegister::Control(_)) => Semantic::ControlRegisterRead,
        Operation::SystemWrite(SystemRegister::Control(_)) => Semantic::ControlRegisterWrite,
        Operation::GlobalDescriptorTable(DescriptorOperation::Load) => {
            Semantic::GlobalDescriptorTableLoad
        }
        Operation::GlobalDescriptorTable(DescriptorOperation::Store) => {
            Semantic::GlobalDescriptorTableStore
        }
        Operation::FxState(FxStateOperation::Save) => Semantic::FxStateSave,
        Operation::FxState(FxStateOperation::Restore) => Semantic::FxStateRestore,
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturn) => {
            Semantic::PrivilegeInterruptReturn
        }
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturnFullContext) => {
            Semantic::PrivilegeInterruptReturnFullContext
        }
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturn) => {
            Semantic::PrivilegeSystemReturn
        }
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext) => {
            Semantic::PrivilegeSystemReturnFullContext
        }
        Operation::TaskRegisterActivate => Semantic::TaskRegisterActivate,
        Operation::TaskRegisterRead => Semantic::TaskRegisterRead,
        Operation::SegmentReload(SegmentReload::Code) => Semantic::CodeSegmentReload,
        Operation::SegmentReload(SegmentReload::Data) => Semantic::DataSegmentReload,
        Operation::SegmentRead(_) => Semantic::SegmentSelectorRead,
        Operation::PortRead | Operation::PortRead16 | Operation::PortRead32 => {
            Semantic::PortRegisterRead
        }
        Operation::PortWrite | Operation::PortWrite16 | Operation::PortWrite32 => {
            Semantic::PortRegisterWrite
        }
        Operation::ModelSpecificRead => Semantic::ModelSpecificRead,
        Operation::ModelSpecificWrite => Semantic::ModelSpecificWrite,
        Operation::CpuFeatureProbe(_) => Semantic::CpuFeatureProbe,
        Operation::TimeStampCounterRead => Semantic::TimeStampCounterRead,
        Operation::MemoryFence(kind) if kind.target() == RegisterTargetApplicability::X86_64 => {
            Semantic::MemoryFence
        }
        Operation::CpuPause => Semantic::CpuPause,
        Operation::CpuNop => Semantic::CpuNop,
        Operation::PrefetchRead { .. } => Semantic::PrefetchRead,
        Operation::ProcessorHalt => Semantic::ProcessorHalt,
        Operation::SwapGsBase => Semantic::SwapGsBase,
        Operation::SoftwareInterrupt(_) => Semantic::SoftwareInterrupt,
        Operation::InterruptControl(_) => Semantic::InterruptControl,
        Operation::SystemRead(SystemRegister::Rflags) => Semantic::SystemRegisterRead,
        Operation::SystemWrite(SystemRegister::Rflags) => Semantic::SystemRegisterWrite,
        Operation::MemoryFence(_)
        | Operation::SystemRead(_)
        | Operation::SystemWrite(_)
        | Operation::Aarch64ReadDit
        | Operation::Aarch64EnableDit
        | Operation::Aarch64RestoreDit
        | Operation::Aarch64SpeculationBarrier
        | Operation::ModelSpecificEntryWrite => return None,
    })
}

// Picks a representative `RegisterOperation` for each catalog `Semantic` because
// the machine-effect catalog keys on semantic kind rather than per-register or
// per-immediate variants.
pub fn operation(semantic: Semantic) -> Option<Operation> {
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    Some(match semantic {
        Semantic::ControlRegisterRead => {
            Operation::SystemRead(SystemRegister::Control(ControlRegister::Cr0))
        }
        Semantic::ControlRegisterWrite => {
            Operation::SystemWrite(SystemRegister::Control(ControlRegister::Cr0))
        }
        Semantic::GlobalDescriptorTableLoad => {
            Operation::GlobalDescriptorTable(DescriptorOperation::Load)
        }
        Semantic::GlobalDescriptorTableStore => {
            Operation::GlobalDescriptorTable(DescriptorOperation::Store)
        }
        Semantic::FxStateSave => Operation::FxState(FxStateOperation::Save),
        Semantic::FxStateRestore => Operation::FxState(FxStateOperation::Restore),
        Semantic::PrivilegeInterruptReturn => {
            Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturn)
        }
        Semantic::PrivilegeInterruptReturnFullContext => {
            Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturnFullContext)
        }
        Semantic::PrivilegeSystemReturn => {
            Operation::PrivilegeExit(PrivilegeExitKind::SystemReturn)
        }
        Semantic::PrivilegeSystemReturnFullContext => {
            Operation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext)
        }
        Semantic::TaskRegisterActivate => Operation::TaskRegisterActivate,
        Semantic::TaskRegisterRead => Operation::TaskRegisterRead,
        Semantic::CodeSegmentReload => Operation::SegmentReload(SegmentReload::Code),
        Semantic::DataSegmentReload => Operation::SegmentReload(SegmentReload::Data),
        Semantic::SegmentSelectorRead => Operation::SegmentRead(SegmentRegister::Code),
        Semantic::PortRegisterRead => Operation::PortRead,
        Semantic::PortRegisterWrite => Operation::PortWrite,
        Semantic::ModelSpecificRead => Operation::ModelSpecificRead,
        Semantic::ModelSpecificWrite => Operation::ModelSpecificWrite,
        Semantic::CpuFeatureProbe => {
            Operation::CpuFeatureProbe(target::CpuFeature::X86_64(target::X86TargetFeature::Sse2))
        }
        Semantic::TimeStampCounterRead => Operation::TimeStampCounterRead,
        Semantic::MemoryFence => Operation::MemoryFence(MemoryFenceKind::Full),
        Semantic::CpuPause => Operation::CpuPause,
        Semantic::CpuNop => Operation::CpuNop,
        Semantic::PrefetchRead => Operation::PrefetchRead { streaming: false },
        Semantic::ProcessorHalt => Operation::ProcessorHalt,
        Semantic::SwapGsBase => Operation::SwapGsBase,
        Semantic::SoftwareInterrupt => Operation::SoftwareInterrupt(0),
        Semantic::InterruptControl => Operation::InterruptControl(InterruptControlKind::Disable),
        Semantic::SystemRegisterRead => Operation::SystemRead(SystemRegister::Rflags),
        Semantic::SystemRegisterWrite => Operation::SystemWrite(SystemRegister::Rflags),
        _ => return None,
    })
}

pub fn family(operation: Operation) -> Option<Family> {
    semantic(operation).map(Family::from)
}

pub fn scratch(operation: Operation) -> &'static [&'static str] {
    match operation {
        Operation::SystemRead(SystemRegister::Control(_)) => &["r10", "r15"],
        Operation::SystemWrite(SystemRegister::Control(_)) => &["rax", "r10", "r11", "r15"],
        Operation::GlobalDescriptorTable(_) | Operation::FxState(FxStateOperation::Save) => {
            &["r10"]
        }
        Operation::FxState(FxStateOperation::Restore) => &[
            "r10", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
            "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ],
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturn) => &["rcx", "r10", "r11"],
        Operation::PrivilegeExit(
            PrivilegeExitKind::InterruptReturnFullContext
            | PrivilegeExitKind::SystemReturnFullContext,
        ) => &[
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12",
            "r13", "r14", "r15",
        ],
        Operation::TaskRegisterActivate => &["r9", "r10", "r11", "condition_flags"],
        Operation::SegmentReload(SegmentReload::Code) => &["r9", "r10", "condition_flags"],
        Operation::SegmentReload(SegmentReload::Data) => {
            &["rcx", "rdx", "r8", "r9", "r10", "r11", "condition_flags"]
        }
        Operation::PortRead | Operation::PortRead16 | Operation::PortRead32 => {
            &["rax", "rdx", "r10"]
        }
        Operation::SystemRead(SystemRegister::Rflags)
        | Operation::SystemWrite(SystemRegister::Rflags) => &["r10", "r15"],
        Operation::PortWrite | Operation::PortWrite16 | Operation::PortWrite32 => {
            &["rax", "rdx", "r10", "r11"]
        }
        Operation::ModelSpecificRead | Operation::ModelSpecificWrite => {
            &["rax", "rcx", "rdx", "r10", "r11"]
        }
        Operation::CpuFeatureProbe(_) => &["rax", "rcx", "rdx", "r11", "condition_flags"],
        Operation::TimeStampCounterRead => &["rax", "rdx"],
        Operation::CpuPause
        | Operation::CpuNop
        | Operation::Aarch64ReadDit
        | Operation::Aarch64EnableDit
        | Operation::Aarch64RestoreDit
        | Operation::Aarch64SpeculationBarrier
        | Operation::PrefetchRead { .. }
        | Operation::ProcessorHalt
        | Operation::SwapGsBase
        | Operation::InterruptControl(_)
        | Operation::MemoryFence(_)
        | Operation::SystemRead(_)
        | Operation::SystemWrite(_)
        | Operation::ModelSpecificEntryWrite
        | Operation::TaskRegisterRead
        | Operation::SegmentRead(_)
        | Operation::PrivilegeExit(_)
        | Operation::SoftwareInterrupt(_) => &[],
    }
}

pub fn effects(operation: Operation) -> MachineEncodedEffects {
    use selected_instructions::ImplicitMachineState as State;
    if operation == Operation::CpuPause || operation == Operation::CpuNop {
        return MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
    }
    if matches!(operation, Operation::MemoryFence(_)) {
        return MachineEncodedEffects::catalog_fence_v1();
    }
    if matches!(operation, Operation::PrefetchRead { .. }) {
        return MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new());
    }
    let cached = super::cached_units();
    let mut encoded = MachineEncodedEffects {
        implicit_state: match operation {
            Operation::SystemRead(SystemRegister::Control(_))
            | Operation::GlobalDescriptorTable(DescriptorOperation::Store)
            | Operation::TaskRegisterRead => State::ControlRead,
            Operation::SystemWrite(SystemRegister::Control(_))
            | Operation::GlobalDescriptorTable(DescriptorOperation::Load)
            | Operation::TaskRegisterActivate => State::ControlWrite,
            Operation::SegmentRead(_) => State::SegmentRead,
            Operation::SwapGsBase => State::SegmentWrite,
            Operation::SegmentReload(_) => State::SegmentReload,
            Operation::FxState(FxStateOperation::Save) => State::FxSave,
            Operation::FxState(FxStateOperation::Restore) => State::FxRestore,
            Operation::PrivilegeExit(_) => State::PrivilegeReturn,
            Operation::SystemRead(_)
            | Operation::SystemWrite(_)
            | Operation::CpuPause
            | Operation::CpuNop
            | Operation::Aarch64ReadDit
            | Operation::Aarch64EnableDit
            | Operation::Aarch64RestoreDit
            | Operation::Aarch64SpeculationBarrier
            | Operation::PrefetchRead { .. }
            | Operation::ProcessorHalt
            | Operation::InterruptControl(_)
            | Operation::MemoryFence(_)
            | Operation::PortRead
            | Operation::PortWrite
            | Operation::PortRead16
            | Operation::PortWrite16
            | Operation::PortRead32
            | Operation::PortWrite32
            | Operation::ModelSpecificRead
            | Operation::ModelSpecificWrite
            | Operation::ModelSpecificEntryWrite
            | Operation::TimeStampCounterRead
            | Operation::CpuFeatureProbe(_)
            | Operation::SoftwareInterrupt(_) => State::None,
        },
        implicit_unit_clobbers: units_of(scratch(operation)),
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        ..MachineEncodedEffects::fallthrough_v1(
            (0..operation.input_carriers().len() as u16).collect(),
            if operation.produces_value() {
                vec![operation.input_carriers().len() as u16]
            } else {
                vec![]
            },
        )
    };
    if operation == Operation::SystemRead(SystemRegister::Rflags)
        || operation == Operation::SystemWrite(SystemRegister::Rflags)
    {
        // `pushfq`/`pop` and `push`/`popfq` transit through an 8-byte stack slot.
        let stack_pointer = cached.rsp_view;
        encoded.implicit_unit_uses = if operation.produces_value() {
            cached.slice(cached.rflags_rsp).to_vec()
        } else {
            cached.slice(cached.rsp).to_vec()
        };
        if !operation.produces_value() {
            encoded.implicit_unit_defs = cached.slice(cached.rflags).to_vec();
        }
        encoded.memory = MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
            stack_pointer,
            byte_count: 8,
        };
        encoded.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            byte_count: 8,
        };
    }
    if operation == Operation::TaskRegisterActivate {
        let stack_pointer = cached.rsp_view;
        encoded.implicit_unit_uses = cached.slice(cached.rsp_control_flags).to_vec();
        encoded.memory = MachineEncodedMemoryEffect::TaskRegisterActivationV1 {
            table_pointer_operand: 0,
            task_pointer_operand: 1,
            selector_operand: 2,
            scratch_pointer_operand: 3,
            table_byte_count_operand: 4,
            stack_pointer,
        };
        encoded.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            byte_count: 8,
        };
    }
    if let Operation::SegmentReload(kind) = operation {
        let stack_pointer = cached.rsp_view;
        encoded.implicit_unit_uses = cached.slice(cached.rsp_control_flags).to_vec();
        encoded.memory = MachineEncodedMemoryEffect::SegmentDescriptorReloadV1 {
            table_pointer_operand: 0,
            selector_operand: 1,
            scratch_pointer_operand: 2,
            table_byte_count_operand: 3,
            stack_pointer,
        };
        encoded.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            // Code reload builds a 16-byte far-return (`cs:rip`) frame; data reload uses 8 bytes.
            byte_count: match kind {
                SegmentReload::Code => 16,
                SegmentReload::Data => 8,
            },
        };
    }
    match operation {
        // `lgdt`/`sgdt` read/write a 10-byte pseudo-descriptor (`u16` limit + `u64` base).
        Operation::GlobalDescriptorTable(DescriptorOperation::Load) => {
            encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 10,
            };
        }
        Operation::GlobalDescriptorTable(DescriptorOperation::Store) => {
            encoded.memory = MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                pointer_operand: 0,
                byte_count: 10,
            };
        }
        // `fxsave`/`fxrstor` touch the 512-byte FXSAVE area (and restore clobbers all XMMs + MXCSR).
        Operation::FxState(FxStateOperation::Save) => {
            encoded.implicit_unit_uses = cached.slice(cached.mxcsr).to_vec();
            encoded.memory = MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                pointer_operand: 0,
                byte_count: 512,
            };
        }
        Operation::FxState(FxStateOperation::Restore) => {
            encoded.implicit_unit_defs = cached.slice(cached.mxcsr).to_vec();
            encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 512,
            };
        }
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturn) => {
            encoded.implicit_unit_uses = cached.slice(cached.rsp).to_vec();
            encoded.implicit_unit_defs = cached.slice(cached.rflags_rsp).to_vec();
            encoded.control = MachineEncodedControlEffect::PrivilegedStopV1;
        }
        // Full-context returns load 15 saved 8-byte GPRs (120 bytes) before `iretq`/`sysretq`.
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturnFullContext) => {
            encoded.implicit_unit_uses = cached.slice(cached.rsp).to_vec();
            encoded.implicit_unit_defs = cached.slice(cached.rflags_rsp).to_vec();
            encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 5,
                byte_count: 120,
            };
            encoded.control = MachineEncodedControlEffect::PrivilegedStopV1;
        }
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturn) => {
            encoded.implicit_unit_defs = cached.slice(cached.rflags).to_vec();
            encoded.control = MachineEncodedControlEffect::PrivilegedStopV1;
        }
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext) => {
            encoded.implicit_unit_uses = cached.slice(cached.rsp).to_vec();
            encoded.implicit_unit_defs = cached.slice(cached.rflags_rsp).to_vec();
            encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 3,
                byte_count: 120,
            };
            encoded.control = MachineEncodedControlEffect::PrivilegedStopV1;
        }
        Operation::CpuPause
        | Operation::CpuNop
        | Operation::Aarch64ReadDit
        | Operation::Aarch64EnableDit
        | Operation::Aarch64RestoreDit
        | Operation::Aarch64SpeculationBarrier
        | Operation::PrefetchRead { .. }
        | Operation::ProcessorHalt
        | Operation::SwapGsBase
        | Operation::InterruptControl(_)
        | Operation::MemoryFence(_)
        | Operation::SystemRead(_)
        | Operation::SystemWrite(_)
        | Operation::PortRead
        | Operation::PortWrite
        | Operation::PortRead16
        | Operation::PortWrite16
        | Operation::PortRead32
        | Operation::PortWrite32
        | Operation::ModelSpecificRead
        | Operation::ModelSpecificWrite
        | Operation::ModelSpecificEntryWrite
        | Operation::TimeStampCounterRead
        | Operation::CpuFeatureProbe(_)
        | Operation::TaskRegisterActivate
        | Operation::TaskRegisterRead
        | Operation::SegmentReload(_)
        | Operation::SegmentRead(_)
        | Operation::SoftwareInterrupt(_) => {}
    }
    if matches!(operation, Operation::InterruptControl(_)) {
        encoded.implicit_unit_uses = cached.slice(cached.control_flags).to_vec();
        encoded.implicit_unit_defs = cached.slice(cached.control_flags).to_vec();
    }
    encoded
}

pub fn declaration(
    operation: Operation,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    if matches!(operation, Operation::MemoryFence(_)) {
        return super::memory_fence::declaration(constraint);
    }
    if operation == Operation::CpuPause {
        return MachineEffectDeclaration::cpu_pause(constraint, 2);
    }
    if operation == Operation::CpuNop {
        return MachineEffectDeclaration::cpu_nop(constraint, 1);
    }
    if matches!(operation, Operation::PrefetchRead { .. }) {
        return MachineEffectDeclaration::prefetch_read(
            constraint,
            crate::encoder_resolved(3, Some(5)),
        );
    }
    MachineEffectDeclaration::single(
        semantic(operation).expect("x86 register operation"),
        constraint,
        if matches!(
            operation,
            Operation::SystemRead(SystemRegister::Rflags)
                | Operation::SystemWrite(SystemRegister::Rflags)
        ) {
            MachineMemoryEffect::TemporaryStackStorageV1
        } else if matches!(operation, Operation::SegmentReload(_)) {
            MachineMemoryEffect::SegmentDescriptorReloadV1
        } else if operation == Operation::TaskRegisterActivate {
            MachineMemoryEffect::TaskRegisterActivationV1
        } else if operation == Operation::GlobalDescriptorTable(DescriptorOperation::Load)
            || operation == Operation::FxState(FxStateOperation::Restore)
            || matches!(
                operation,
                Operation::PrivilegeExit(
                    PrivilegeExitKind::InterruptReturnFullContext
                        | PrivilegeExitKind::SystemReturnFullContext
                )
            )
        {
            MachineMemoryEffect::ReadPointerV1
        } else if operation == Operation::GlobalDescriptorTable(DescriptorOperation::Store)
            || operation == Operation::FxState(FxStateOperation::Save)
        {
            MachineMemoryEffect::WritePointerV1
        } else {
            MachineMemoryEffect::NoneV1
        },
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ExternalEffect,
        family(operation).expect("x86 register family"),
        if matches!(
            operation,
            Operation::ProcessorHalt | Operation::InterruptControl(_)
        ) {
            MachineSizeKnowledge::ExactBytes(1)
        } else if matches!(operation, Operation::SoftwareInterrupt(_)) {
            MachineSizeKnowledge::ExactBytes(2)
        } else if operation == Operation::SwapGsBase {
            MachineSizeKnowledge::ExactBytes(3)
        } else if matches!(operation, Operation::CpuFeatureProbe(_)) {
            crate::encoder_resolved(1, Some(128))
        } else {
            crate::encoder_resolved(
                1,
                Some(
                    if matches!(
                        operation,
                        Operation::TaskRegisterActivate | Operation::SegmentReload(_)
                    ) {
                        512
                    } else if matches!(
                        operation,
                        Operation::PrivilegeExit(
                            PrivilegeExitKind::InterruptReturnFullContext
                                | PrivilegeExitKind::SystemReturnFullContext
                        )
                    ) {
                        128
                    } else {
                        40
                    },
                ),
            )
        },
        effects(operation),
    )
}
