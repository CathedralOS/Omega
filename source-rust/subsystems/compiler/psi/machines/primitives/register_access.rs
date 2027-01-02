// Support module defining architectural register, port, MSR, fence, and CPU-control access events.

use language_core::inline_assembly::{
    AsmInterruptControlKind, AsmRegisterOperation, AsmSystemRegister,
};
use semantic_vocabulary::{MachineId, PlaceId, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterAccessEvent<Operand = ValueId> {
    CpuPause,
    CpuNop,
    Aarch64ReadDit,
    Aarch64EnableDit,
    Aarch64RestoreDit {
        value: Operand,
    },
    Aarch64SpeculationBarrier,
    PrefetchRead {
        source: PlaceId,
        streaming: bool,
    },
    ProcessorHalt,
    SwapGsBase,
    SoftwareInterrupt {
        vector: u8,
    },
    MemoryFence {
        kind: language_core::inline_assembly::AsmFenceKind,
    },
    InterruptControl {
        kind: AsmInterruptControlKind,
    },
    Read {
        register: AsmSystemRegister,
    },
    Write {
        register: AsmSystemRegister,
        value: Operand,
    },
    PortRead {
        port: Operand,
    },
    PortWrite {
        port: Operand,
        value: Operand,
    },
    PortRead16 {
        port: Operand,
    },
    PortWrite16 {
        port: Operand,
        value: Operand,
    },
    PortRead32 {
        port: Operand,
    },
    PortWrite32 {
        port: Operand,
        value: Operand,
    },
    ModelSpecificRead {
        index: Operand,
    },
    ModelSpecificWrite {
        index: Operand,
        value: Operand,
    },
    /// Write a compiler-sealed symbolic entry-stub identity to an admitted MSR (`IA32_LSTAR`).
    ModelSpecificEntryWrite {
        index: Operand,
        target: MachineId,
    },
    CpuFeatureProbe(language_core::cpu_features::CpuFeature),
    TimeStampCounterRead,
}

impl<Operand> RegisterAccessEvent<Operand> {
    pub const fn operation(&self) -> AsmRegisterOperation {
        match self {
            Self::ProcessorHalt => AsmRegisterOperation::ProcessorHalt,
            Self::CpuPause => AsmRegisterOperation::CpuPause,
            Self::CpuNop => AsmRegisterOperation::CpuNop,
            Self::Aarch64ReadDit => AsmRegisterOperation::Aarch64ReadDit,
            Self::Aarch64EnableDit => AsmRegisterOperation::Aarch64EnableDit,
            Self::Aarch64RestoreDit { .. } => AsmRegisterOperation::Aarch64RestoreDit,
            Self::Aarch64SpeculationBarrier => AsmRegisterOperation::Aarch64SpeculationBarrier,
            Self::PrefetchRead { streaming, .. } => AsmRegisterOperation::PrefetchRead {
                streaming: *streaming,
            },
            Self::SwapGsBase => AsmRegisterOperation::SwapGsBase,
            Self::SoftwareInterrupt { vector } => AsmRegisterOperation::SoftwareInterrupt(*vector),
            Self::MemoryFence { kind } => AsmRegisterOperation::MemoryFence(*kind),
            Self::InterruptControl { kind } => AsmRegisterOperation::InterruptControl(*kind),
            Self::Read { register } => AsmRegisterOperation::SystemRead(*register),
            Self::Write { register, .. } => AsmRegisterOperation::SystemWrite(*register),
            Self::PortRead { .. } => AsmRegisterOperation::PortRead,
            Self::PortWrite { .. } => AsmRegisterOperation::PortWrite,
            Self::PortRead16 { .. } => AsmRegisterOperation::PortRead16,
            Self::PortWrite16 { .. } => AsmRegisterOperation::PortWrite16,
            Self::PortRead32 { .. } => AsmRegisterOperation::PortRead32,
            Self::PortWrite32 { .. } => AsmRegisterOperation::PortWrite32,
            Self::ModelSpecificRead { .. } => AsmRegisterOperation::ModelSpecificRead,
            Self::ModelSpecificWrite { .. } => AsmRegisterOperation::ModelSpecificWrite,
            Self::ModelSpecificEntryWrite { .. } => AsmRegisterOperation::ModelSpecificEntryWrite,
            Self::CpuFeatureProbe(feature) => AsmRegisterOperation::CpuFeatureProbe(*feature),
            Self::TimeStampCounterRead => AsmRegisterOperation::TimeStampCounterRead,
        }
    }

    // Pack inputs into a fixed 2-slot option array so iterating operands never
    // allocates on the heap.
    pub fn inputs(&self) -> impl Iterator<Item = &Operand> {
        match self {
            Self::Read { .. }
            | Self::CpuFeatureProbe(_)
            | Self::TimeStampCounterRead
            | Self::ProcessorHalt
            | Self::CpuPause
            | Self::CpuNop
            | Self::Aarch64ReadDit
            | Self::Aarch64EnableDit
            | Self::Aarch64SpeculationBarrier
            | Self::PrefetchRead { .. }
            | Self::SwapGsBase
            | Self::SoftwareInterrupt { .. }
            | Self::InterruptControl { .. }
            | Self::MemoryFence { .. } => [None, None],
            Self::Write { value, .. } | Self::Aarch64RestoreDit { value } => [Some(value), None],
            Self::PortRead { port } | Self::PortRead16 { port } | Self::PortRead32 { port } => {
                [Some(port), None]
            }
            Self::PortWrite { port, value }
            | Self::PortWrite16 { port, value }
            | Self::PortWrite32 { port, value } => [Some(port), Some(value)],
            Self::ModelSpecificRead { index } => [Some(index), None],
            Self::ModelSpecificWrite { index, value } => [Some(index), Some(value)],
            Self::ModelSpecificEntryWrite { index, .. } => [Some(index), None],
        }
        .into_iter()
        .flatten()
    }

    pub fn try_map_inputs<Other, Error>(
        &self,
        mut map: impl FnMut(&Operand) -> Result<Other, Error>,
    ) -> Result<RegisterAccessEvent<Other>, Error> {
        Ok(match self {
            Self::ProcessorHalt => RegisterAccessEvent::ProcessorHalt,
            Self::CpuPause => RegisterAccessEvent::CpuPause,
            Self::CpuNop => RegisterAccessEvent::CpuNop,
            Self::Aarch64ReadDit => RegisterAccessEvent::Aarch64ReadDit,
            Self::Aarch64EnableDit => RegisterAccessEvent::Aarch64EnableDit,
            Self::Aarch64RestoreDit { value } => {
                RegisterAccessEvent::Aarch64RestoreDit { value: map(value)? }
            }
            Self::Aarch64SpeculationBarrier => RegisterAccessEvent::Aarch64SpeculationBarrier,
            Self::PrefetchRead { source, streaming } => RegisterAccessEvent::PrefetchRead {
                source: *source,
                streaming: *streaming,
            },
            Self::SwapGsBase => RegisterAccessEvent::SwapGsBase,
            Self::SoftwareInterrupt { vector } => {
                RegisterAccessEvent::SoftwareInterrupt { vector: *vector }
            }
            Self::MemoryFence { kind } => RegisterAccessEvent::MemoryFence { kind: *kind },
            Self::InterruptControl { kind } => {
                RegisterAccessEvent::InterruptControl { kind: *kind }
            }
            Self::Read { register } => RegisterAccessEvent::Read {
                register: *register,
            },
            Self::Write { register, value } => RegisterAccessEvent::Write {
                register: *register,
                value: map(value)?,
            },
            Self::PortRead { port } => RegisterAccessEvent::PortRead { port: map(port)? },
            Self::PortWrite { port, value } => RegisterAccessEvent::PortWrite {
                port: map(port)?,
                value: map(value)?,
            },
            Self::PortRead16 { port } => RegisterAccessEvent::PortRead16 { port: map(port)? },
            Self::PortWrite16 { port, value } => RegisterAccessEvent::PortWrite16 {
                port: map(port)?,
                value: map(value)?,
            },
            Self::PortRead32 { port } => RegisterAccessEvent::PortRead32 { port: map(port)? },
            Self::PortWrite32 { port, value } => RegisterAccessEvent::PortWrite32 {
                port: map(port)?,
                value: map(value)?,
            },
            Self::ModelSpecificRead { index } => {
                RegisterAccessEvent::ModelSpecificRead { index: map(index)? }
            }
            Self::ModelSpecificWrite { index, value } => RegisterAccessEvent::ModelSpecificWrite {
                index: map(index)?,
                value: map(value)?,
            },
            Self::ModelSpecificEntryWrite { index, target } => {
                RegisterAccessEvent::ModelSpecificEntryWrite {
                    index: map(index)?,
                    target: *target,
                }
            }
            Self::CpuFeatureProbe(feature) => RegisterAccessEvent::CpuFeatureProbe(*feature),
            Self::TimeStampCounterRead => RegisterAccessEvent::TimeStampCounterRead,
        })
    }
}

impl<Operand: Copy> RegisterAccessEvent<Operand> {
    pub fn map_operands(&mut self, mut map: impl FnMut(Operand) -> Operand) {
        match self {
            Self::CpuPause
            | Self::CpuNop
            | Self::Aarch64ReadDit
            | Self::Aarch64EnableDit
            | Self::Aarch64SpeculationBarrier
            | Self::PrefetchRead { .. }
            | Self::ProcessorHalt
            | Self::SwapGsBase
            | Self::SoftwareInterrupt { .. }
            | Self::MemoryFence { .. }
            | Self::InterruptControl { .. }
            | Self::Read { .. }
            | Self::CpuFeatureProbe(_)
            | Self::TimeStampCounterRead => {}
            Self::Write { value, .. } | Self::Aarch64RestoreDit { value } => *value = map(*value),
            Self::PortRead { port } | Self::PortRead16 { port } | Self::PortRead32 { port } => {
                *port = map(*port);
            }
            Self::PortWrite { port, value }
            | Self::PortWrite16 { port, value }
            | Self::PortWrite32 { port, value } => {
                *port = map(*port);
                *value = map(*value);
            }
            Self::ModelSpecificRead { index } | Self::ModelSpecificEntryWrite { index, .. } => {
                *index = map(*index);
            }
            Self::ModelSpecificWrite { index, value } => {
                *index = map(*index);
                *value = map(*value);
            }
        }
    }
}
