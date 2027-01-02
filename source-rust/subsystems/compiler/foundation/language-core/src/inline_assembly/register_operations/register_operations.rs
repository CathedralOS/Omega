// We define `AsmRegisterCarrier` and `AsmRegisterOperation` -- the closed
// catalog of register, port I/O, MSR, fence, descriptor-table, segment, FX
// state, software-interrupt, and privilege-exit operations carried through Psi
// and native lowering. Each operation has a stable 16-bit `catalog_tag`
// partitioned by high byte (`0x00xx` system read, `0x01xx` system write,
// `0x02xx` port I/O, `0x03xx` MSR/TSC, `0x04xx` processor/interrupt control,
// `0x05xx` fences and hints, `0x06xx` GDT/TR/segment/privilege/FX state,
// `0x07xx` software interrupt vector, `0x08xx`/`0x09xx` native-only CPU feature
// probes), along with its exact operand/result carriers, authority requirement,
// target applicability, and Psi admission predicate.

// Scope boundary: this submodule owns only the lowered operation identities,
// carrier signatures, and wire tags; source-level mnemonic contracts live in
// `inline_assembly.rs`, and instruction emission lives in `psi-to-code`.

// Provenance: round-trip and signature tests live in `tests.rs` beside this
// file.

use crate::descriptor_tables::{SegmentRegister, SegmentReload};

use super::{
    AsmFenceKind, AsmFxStateOperation, AsmGlobalDescriptorTableOperation, AsmInterruptControlKind,
    AsmPrivilegeExitKind, AsmSystemRegister, AsmTargetApplicability,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmRegisterCarrier {
    U8,
    U16,
    U32,
    U64,
}

impl AsmRegisterCarrier {
    pub const fn bits(self) -> u16 {
        match self {
            Self::U8 => 8,
            Self::U16 => 16,
            Self::U32 => 32,
            Self::U64 => 64,
        }
    }
    pub const fn name(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmRegisterOperation {
    CpuPause,
    CpuNop,
    /// Unprivileged AArch64 `mrs Xt, DIT` (`FEAT_DIT`): reads incoming `PSTATE.DIT` state.
    Aarch64ReadDit,
    /// Unprivileged AArch64 `msr DIT, #1` (`FEAT_DIT`): enables `PSTATE.DIT`.
    Aarch64EnableDit,
    /// Unprivileged AArch64 `msr DIT, Xt` (`FEAT_DIT`): restores saved `PSTATE.DIT` state.
    Aarch64RestoreDit,
    /// Unprivileged AArch64 `sb` (`FEAT_SB`): speculation barrier synchronizing timing state.
    Aarch64SpeculationBarrier,
    PrefetchRead {
        streaming: bool,
    },
    ProcessorHalt, // Stop instruction execution until the architecture's admitted wake event.
    SwapGsBase, // Exchange active GS.base and IA32_KERNEL_GS_BASE on x86-64 privilege boundaries.
    InterruptControl(AsmInterruptControlKind),
    MemoryFence(AsmFenceKind), // Ordering event with exact architecture and access mask retained.
    SystemRead(AsmSystemRegister),
    SystemWrite(AsmSystemRegister),
    PortRead,
    PortWrite,
    PortRead16,
    PortWrite16,
    PortRead32,
    PortWrite32,
    ModelSpecificRead,
    ModelSpecificWrite,
    /// Write a compiler-sealed symbolic entry-stub identity to an admitted MSR (`IA32_LSTAR`).
    ModelSpecificEntryWrite,
    TimeStampCounterRead,
    CpuFeatureProbe(crate::cpu_features::CpuFeature),
    GlobalDescriptorTable(AsmGlobalDescriptorTableOperation), // Native descriptor access; byte loan retained separately.
    TaskRegisterActivate,
    TaskRegisterRead,
    SegmentReload(SegmentReload),
    SegmentRead(SegmentRegister),
    PrivilegeExit(AsmPrivilegeExitKind), // Non-local privilege-transition exit (`iretq`/`sysretq`).
    FxState(AsmFxStateOperation), // Unprivileged 512-byte 16-byte-aligned FPU/SSE save/restore.
    SoftwareInterrupt(u8), // x86-64 `int imm8` (`CD ib`) targeting an installed interrupt vector.
}

impl AsmRegisterOperation {
    pub const fn catalog_tag(self) -> u16 {
        match self {
            Self::SoftwareInterrupt(vector) => 0x700 | vector as u16,
            Self::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturn) => 0x630,
            Self::PrivilegeExit(AsmPrivilegeExitKind::SystemReturn) => 0x631,
            Self::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturnFullContext) => 0x632,
            Self::PrivilegeExit(AsmPrivilegeExitKind::SystemReturnFullContext) => 0x633,
            Self::FxState(AsmFxStateOperation::Save) => 0x640,
            Self::FxState(AsmFxStateOperation::Restore) => 0x641,
            Self::TaskRegisterActivate => 0x602,
            Self::TaskRegisterRead => 0x603,
            Self::SegmentReload(kind) => 0x610 | kind.code() as u16,
            Self::SegmentRead(register) => 0x620 | register.code() as u16,
            Self::GlobalDescriptorTable(AsmGlobalDescriptorTableOperation::Store) => 0x600,
            Self::GlobalDescriptorTable(AsmGlobalDescriptorTableOperation::Load) => 0x601,
            Self::CpuPause => 0x506,
            Self::PrefetchRead { streaming } => 0x507 + streaming as u16,
            Self::CpuNop => 0x509,
            Self::Aarch64ReadDit => 0x50a,
            Self::Aarch64EnableDit => 0x50b,
            Self::Aarch64RestoreDit => 0x50c,
            Self::Aarch64SpeculationBarrier => 0x50d,
            Self::ProcessorHalt => 0x400,
            Self::InterruptControl(AsmInterruptControlKind::Disable) => 0x401,
            Self::InterruptControl(AsmInterruptControlKind::Enable) => 0x402,
            Self::SwapGsBase => 0x403,
            Self::MemoryFence(AsmFenceKind::Load) => 0x500,
            Self::MemoryFence(AsmFenceKind::Store) => 0x501,
            Self::MemoryFence(AsmFenceKind::Full) => 0x502,
            Self::MemoryFence(AsmFenceKind::Aarch64Load) => 0x503,
            Self::MemoryFence(AsmFenceKind::Aarch64Store) => 0x504,
            Self::MemoryFence(AsmFenceKind::Aarch64Full) => 0x505,
            Self::SystemRead(register) => register.catalog_id() as u16,
            Self::SystemWrite(register) => 0x100 | register.catalog_id() as u16,
            Self::PortRead => 0x200,
            Self::PortWrite => 0x201,
            Self::PortRead16 => 0x202,
            Self::PortWrite16 => 0x203,
            Self::PortRead32 => 0x204,
            Self::PortWrite32 => 0x205,
            Self::ModelSpecificRead => 0x300,
            Self::ModelSpecificWrite => 0x301,
            Self::ModelSpecificEntryWrite => 0x302,
            Self::TimeStampCounterRead => 0x303,
            Self::CpuFeatureProbe(crate::cpu_features::CpuFeature::X86_64(feature)) => {
                0x800 | feature.tag() as u16
            }
            Self::CpuFeatureProbe(crate::cpu_features::CpuFeature::Aarch64(feature)) => {
                0x900 | feature.tag() as u16
            }
        }
    }

    // @Note: `0x8xx`/`0x9xx` (`CpuFeatureProbe`) are intentionally omitted here
    // because `CpuFeatureProbe` is native-expansion-only (`is_admitted` returns
    // `false`); Psi carries the dedicated `CpuSupports` operation instead.
    pub const fn from_catalog_tag(tag: u16) -> Option<Self> {
        match tag {
            0x700..=0x7ff => return Some(Self::SoftwareInterrupt((tag & 0xff) as u8)),
            0x630 => return Some(Self::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturn)),
            0x631 => return Some(Self::PrivilegeExit(AsmPrivilegeExitKind::SystemReturn)),
            0x632 => {
                return Some(Self::PrivilegeExit(
                    AsmPrivilegeExitKind::InterruptReturnFullContext,
                ));
            }
            0x633 => {
                return Some(Self::PrivilegeExit(
                    AsmPrivilegeExitKind::SystemReturnFullContext,
                ));
            }
            0x640 => return Some(Self::FxState(AsmFxStateOperation::Save)),
            0x641 => return Some(Self::FxState(AsmFxStateOperation::Restore)),
            0x602 => return Some(Self::TaskRegisterActivate),
            0x603 => return Some(Self::TaskRegisterRead),
            0x610..=0x611 => {
                return match SegmentReload::from_code((tag & 0xf) as u8) {
                    Some(kind) => Some(Self::SegmentReload(kind)),
                    None => None,
                };
            }
            0x620..=0x625 => {
                return match SegmentRegister::from_code((tag & 0xf) as u8) {
                    Some(register) => Some(Self::SegmentRead(register)),
                    None => None,
                };
            }
            0x600 => {
                return Some(Self::GlobalDescriptorTable(
                    AsmGlobalDescriptorTableOperation::Store,
                ));
            }
            0x601 => {
                return Some(Self::GlobalDescriptorTable(
                    AsmGlobalDescriptorTableOperation::Load,
                ));
            }
            0x506 => return Some(Self::CpuPause),
            0x507 | 0x508 => {
                return Some(Self::PrefetchRead {
                    streaming: tag == 0x508,
                });
            }
            0x509 => return Some(Self::CpuNop),
            0x50a => return Some(Self::Aarch64ReadDit),
            0x50b => return Some(Self::Aarch64EnableDit),
            0x50c => return Some(Self::Aarch64RestoreDit),
            0x50d => return Some(Self::Aarch64SpeculationBarrier),
            0x400 => return Some(Self::ProcessorHalt),
            0x401 => return Some(Self::InterruptControl(AsmInterruptControlKind::Disable)),
            0x402 => return Some(Self::InterruptControl(AsmInterruptControlKind::Enable)),
            0x403 => return Some(Self::SwapGsBase),
            0x500 => return Some(Self::MemoryFence(AsmFenceKind::Load)),
            0x501 => return Some(Self::MemoryFence(AsmFenceKind::Store)),
            0x502 => return Some(Self::MemoryFence(AsmFenceKind::Full)),
            0x503 => return Some(Self::MemoryFence(AsmFenceKind::Aarch64Load)),
            0x504 => return Some(Self::MemoryFence(AsmFenceKind::Aarch64Store)),
            0x505 => return Some(Self::MemoryFence(AsmFenceKind::Aarch64Full)),
            0x200 => return Some(Self::PortRead),
            0x201 => return Some(Self::PortWrite),
            0x202 => return Some(Self::PortRead16),
            0x203 => return Some(Self::PortWrite16),
            0x204 => return Some(Self::PortRead32),
            0x205 => return Some(Self::PortWrite32),
            0x300 => return Some(Self::ModelSpecificRead),
            0x301 => return Some(Self::ModelSpecificWrite),
            0x302 => return Some(Self::ModelSpecificEntryWrite),
            0x303 => return Some(Self::TimeStampCounterRead),
            _ => {}
        }
        let Some(register) = AsmSystemRegister::from_catalog_id((tag & 0xff) as u8) else {
            return None;
        };
        match tag >> 8 {
            0 => Some(Self::SystemRead(register)),
            1 if register.write_intrinsic_name().is_some() => Some(Self::SystemWrite(register)),
            _ => None,
        }
    }

    pub fn from_intrinsic_name(name: &str) -> Option<Self> {
        match name {
            "asm#hlt" => return Some(Self::ProcessorHalt),
            "asm#swapgs" => return Some(Self::SwapGsBase),
            "asm#port_in" => return Some(Self::PortRead),
            "asm#port_out" => return Some(Self::PortWrite),
            "asm#port_in16" => return Some(Self::PortRead16),
            "asm#port_out16" => return Some(Self::PortWrite16),
            "asm#port_in32" => return Some(Self::PortRead32),
            "asm#port_out32" => return Some(Self::PortWrite32),
            "asm#rdmsr" => return Some(Self::ModelSpecificRead),
            "asm#wrmsr" => return Some(Self::ModelSpecificWrite),
            "asm#rdtsc" => return Some(Self::TimeStampCounterRead),
            "asm#nop" => return Some(Self::CpuNop),
            "asm#aarch64_read_dit" => return Some(Self::Aarch64ReadDit),
            "asm#aarch64_enable_dit" => return Some(Self::Aarch64EnableDit),
            "asm#aarch64_restore_dit" => return Some(Self::Aarch64RestoreDit),
            "asm#aarch64_sb" => return Some(Self::Aarch64SpeculationBarrier),
            _ => {}
        }
        if let Some(kind) = AsmInterruptControlKind::from_intrinsic_name(name) {
            return Some(Self::InterruptControl(kind));
        }
        if let Some(kind) = AsmFenceKind::from_intrinsic_name(name) {
            return Some(Self::MemoryFence(kind));
        }
        AsmSystemRegister::from_read_intrinsic_name(name)
            .map(Self::SystemRead)
            .or_else(|| AsmSystemRegister::from_write_intrinsic_name(name).map(Self::SystemWrite))
    }

    pub const fn requires_service_authority(self) -> bool {
        !matches!(
            self,
            Self::SystemRead(AsmSystemRegister::Rflags)
                | Self::CpuFeatureProbe(_)
                | Self::TimeStampCounterRead
                | Self::CpuPause
                | Self::CpuNop
                | Self::Aarch64ReadDit
                | Self::Aarch64EnableDit
                | Self::Aarch64RestoreDit
                | Self::Aarch64SpeculationBarrier
                | Self::PrefetchRead { .. }
                | Self::MemoryFence(_)
                | Self::FxState(_)
        )
    }

    pub const fn produces_value(self) -> bool {
        self.result_carrier().is_some()
    }

    pub const fn input_carriers(self) -> &'static [AsmRegisterCarrier] {
        use AsmRegisterCarrier::*;
        match self {
            Self::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturn) => {
                &[U64, U64, U64, U64, U64]
            }
            Self::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturnFullContext) => {
                &[U64, U64, U64, U64, U64, U64]
            }
            Self::PrivilegeExit(AsmPrivilegeExitKind::SystemReturn) => &[U64, U64],
            Self::PrivilegeExit(AsmPrivilegeExitKind::SystemReturnFullContext) => {
                &[U64, U64, U64, U64]
            }
            Self::TaskRegisterActivate => &[U64, U64, U16, U64, U64],
            Self::TaskRegisterRead | Self::SegmentRead(_) => &[],
            Self::SegmentReload(_) => &[U64, U16, U64, U64],
            Self::SystemRead(_)
            | Self::CpuFeatureProbe(_)
            | Self::TimeStampCounterRead
            | Self::ProcessorHalt
            | Self::CpuPause
            | Self::CpuNop
            | Self::Aarch64ReadDit
            | Self::Aarch64EnableDit
            | Self::Aarch64SpeculationBarrier
            | Self::SwapGsBase
            | Self::SoftwareInterrupt(_)
            | Self::InterruptControl(_)
            | Self::MemoryFence(_) => &[],
            Self::SystemWrite(_)
            | Self::Aarch64RestoreDit
            | Self::GlobalDescriptorTable(_)
            | Self::FxState(_)
            | Self::PrefetchRead { .. } => &[U64],
            Self::PortRead | Self::PortRead16 | Self::PortRead32 => &[U16],
            Self::PortWrite => &[U16, U8],
            Self::PortWrite16 => &[U16, U16],
            Self::PortWrite32 => &[U16, U32],
            Self::ModelSpecificRead | Self::ModelSpecificEntryWrite => &[U32],
            Self::ModelSpecificWrite => &[U32, U64],
        }
    }

    pub const fn result_carrier(self) -> Option<AsmRegisterCarrier> {
        match self {
            Self::SystemRead(_)
            | Self::Aarch64ReadDit
            | Self::ModelSpecificRead
            | Self::TimeStampCounterRead => Some(AsmRegisterCarrier::U64),
            Self::CpuFeatureProbe(_)
            | Self::PortRead
            | Self::TaskRegisterActivate
            | Self::SegmentReload(_) => Some(AsmRegisterCarrier::U8),
            Self::PortRead16 | Self::TaskRegisterRead | Self::SegmentRead(_) => {
                Some(AsmRegisterCarrier::U16)
            }
            Self::PortRead32 => Some(AsmRegisterCarrier::U32),
            Self::CpuPause
            | Self::CpuNop
            | Self::Aarch64EnableDit
            | Self::Aarch64RestoreDit
            | Self::Aarch64SpeculationBarrier
            | Self::PrefetchRead { .. }
            | Self::ProcessorHalt
            | Self::SwapGsBase
            | Self::InterruptControl(_)
            | Self::MemoryFence(_)
            | Self::SystemWrite(_)
            | Self::PortWrite
            | Self::PortWrite16
            | Self::PortWrite32
            | Self::ModelSpecificWrite
            | Self::ModelSpecificEntryWrite
            | Self::GlobalDescriptorTable(_)
            | Self::PrivilegeExit(_)
            | Self::FxState(_)
            | Self::SoftwareInterrupt(_) => None,
        }
    }

    pub const fn target_applicability(self) -> AsmTargetApplicability {
        match self {
            Self::SystemRead(register) | Self::SystemWrite(register) => {
                register.target_applicability()
            }
            Self::MemoryFence(kind) => kind.target(),
            Self::CpuFeatureProbe(crate::cpu_features::CpuFeature::Aarch64(_))
            | Self::Aarch64ReadDit
            | Self::Aarch64EnableDit
            | Self::Aarch64RestoreDit
            | Self::Aarch64SpeculationBarrier => AsmTargetApplicability::Aarch64,
            Self::CpuPause | Self::CpuNop | Self::PrefetchRead { .. } => {
                AsmTargetApplicability::Any
            }
            Self::ProcessorHalt
            | Self::SwapGsBase
            | Self::InterruptControl(_)
            | Self::PortRead
            | Self::PortWrite
            | Self::PortRead16
            | Self::PortWrite16
            | Self::PortRead32
            | Self::PortWrite32
            | Self::ModelSpecificRead
            | Self::ModelSpecificWrite
            | Self::ModelSpecificEntryWrite
            | Self::TimeStampCounterRead
            | Self::CpuFeatureProbe(crate::cpu_features::CpuFeature::X86_64(_))
            | Self::GlobalDescriptorTable(_)
            | Self::TaskRegisterActivate
            | Self::TaskRegisterRead
            | Self::SegmentReload(_)
            | Self::SegmentRead(_)
            | Self::PrivilegeExit(_)
            | Self::FxState(_)
            | Self::SoftwareInterrupt(_) => AsmTargetApplicability::X86_64,
        }
    }

    pub const fn is_admitted(self) -> bool {
        match self {
            // Native expansion only. Psi carries the dedicated CpuSupports operation.
            Self::CpuFeatureProbe(_) => false,
            Self::SystemRead(_)
            | Self::PortRead
            | Self::PortWrite
            | Self::PortRead16
            | Self::PortWrite16
            | Self::PortRead32
            | Self::PortWrite32
            | Self::ModelSpecificRead
            | Self::TimeStampCounterRead
            | Self::ProcessorHalt
            | Self::CpuPause
            | Self::CpuNop
            | Self::Aarch64ReadDit
            | Self::Aarch64EnableDit
            | Self::Aarch64RestoreDit
            | Self::Aarch64SpeculationBarrier
            | Self::SwapGsBase
            | Self::SoftwareInterrupt(_)
            | Self::InterruptControl(_)
            | Self::MemoryFence(_)
            | Self::PrefetchRead { .. }
            | Self::ModelSpecificWrite
            | Self::ModelSpecificEntryWrite
            | Self::GlobalDescriptorTable(_)
            | Self::FxState(_)
            | Self::PrivilegeExit(_)
            | Self::TaskRegisterActivate
            | Self::TaskRegisterRead
            | Self::SegmentReload(_)
            | Self::SegmentRead(_) => true,
            Self::SystemWrite(register) => register.write_intrinsic_name().is_some(),
        }
    }
}

#[cfg(test)]
mod tests;
