// Encodes AArch64 `dmb` memory fences and admitted EL1 system-register
// `mrs`/`msr` instructions.
use super::super::Aarch64SelectedFormEncodingError as Error;
use selected_instructions::{MemoryFenceKind, RegisterOperation, SystemRegister};
pub(crate) use target_aarch64::form_effects::register_access::effects;

// Pre-packed 15-bit `(o0:op1:CRn:CRm:op2)` selectors placed at bits [19:5] of
// `mrs` / `msr`.
const SYSREG_TABLE: [(SystemRegister, u16); 9] = [
    (SystemRegister::SctlrEl1, 0xc080),
    (SystemRegister::TcrEl1, 0xc102),
    (SystemRegister::Ttbr0El1, 0xc100),
    (SystemRegister::Ttbr1El1, 0xc101),
    (SystemRegister::MairEl1, 0xc510),
    (SystemRegister::VbarEl1, 0xc600),
    (SystemRegister::TpidrEl1, 0xc684),
    (SystemRegister::EsrEl1, 0xc290),
    (SystemRegister::FarEl1, 0xc300),
];

pub(crate) fn encode_fence(kind: MemoryFenceKind) -> Option<Vec<u8>> {
    let option: u32 = match kind {
        MemoryFenceKind::Aarch64Load => 0xd,
        MemoryFenceKind::Aarch64Store => 0xe,
        MemoryFenceKind::Aarch64Full => 0xf,
        MemoryFenceKind::Load | MemoryFenceKind::Store | MemoryFenceKind::Full => return None,
    };
    Some((0xd503_30bf_u32 | (option << 8)).to_le_bytes().to_vec())
}

pub(crate) fn encode(operation: RegisterOperation, registers: &[u8]) -> Result<Vec<u8>, Error> {
    let [operand] = registers else {
        return Err(Error::OperandCountMismatch);
    };
    if *operand > 30 || !operation.is_admitted() {
        return Err(Error::AlternativeMismatch);
    }
    let (base, register) = match operation {
        RegisterOperation::Aarch64ReadDit => {
            let word = crate::MRS_DIT_BASE | u32::from(*operand);
            return Ok(word.to_le_bytes().to_vec());
        }
        RegisterOperation::Aarch64RestoreDit => {
            let word = crate::MSR_DIT_REG_BASE | u32::from(*operand);
            return Ok(word.to_le_bytes().to_vec());
        }
        RegisterOperation::SystemRead(system_register) => (0xd520_0000_u32, system_register),
        RegisterOperation::SystemWrite(system_register) => (0xd500_0000_u32, system_register),
        RegisterOperation::CpuPause
        | RegisterOperation::CpuNop
        | RegisterOperation::Aarch64EnableDit
        | RegisterOperation::Aarch64SpeculationBarrier
        | RegisterOperation::PrefetchRead { .. }
        | RegisterOperation::ProcessorHalt
        | RegisterOperation::SwapGsBase
        | RegisterOperation::InterruptControl(_)
        | RegisterOperation::MemoryFence(_)
        | RegisterOperation::PortRead
        | RegisterOperation::PortWrite
        | RegisterOperation::PortRead16
        | RegisterOperation::PortWrite16
        | RegisterOperation::PortRead32
        | RegisterOperation::PortWrite32
        | RegisterOperation::ModelSpecificRead
        | RegisterOperation::ModelSpecificWrite
        | RegisterOperation::ModelSpecificEntryWrite
        | RegisterOperation::TimeStampCounterRead
        | RegisterOperation::CpuFeatureProbe(_)
        | RegisterOperation::GlobalDescriptorTable(_)
        | RegisterOperation::TaskRegisterActivate
        | RegisterOperation::TaskRegisterRead
        | RegisterOperation::SegmentReload(_)
        | RegisterOperation::SegmentRead(_)
        | RegisterOperation::PrivilegeExit(_)
        | RegisterOperation::FxState(_)
        | RegisterOperation::SoftwareInterrupt(_) => return Err(Error::AlternativeMismatch),
    };
    let sel = SYSREG_TABLE
        .iter()
        .find(|(system_register, _)| *system_register == register)
        .map(|(_, encoding)| *encoding)
        .ok_or(Error::AlternativeMismatch)?;
    Ok((base | (u32::from(sel) << 5) | u32::from(*operand))
        .to_le_bytes()
        .to_vec())
}
