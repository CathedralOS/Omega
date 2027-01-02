// Maps retained x86-64 MSR selector constants to their architectural `StateEffectsEvidence` (`ControlState` or `SegmentState`).

use calling_conventions::{MachineState, MachineStateSet, RegisterSet, StateEffectsEvidence};
use selected_instructions::RegisterOperation;

const IA32_APIC_BASE: u32 = 0x0000_001b;
const IA32_MTRRCAP: u32 = 0x0000_00fe;
const IA32_MTRR_PHYSBASE0: u32 = 0x0000_0200;
const IA32_MTRR_PHYSMASK9: u32 = 0x0000_0213;
const IA32_MTRR_FIX64K_00000: u32 = 0x0000_0250;
const IA32_MTRR_FIX16K_80000: u32 = 0x0000_0258;
const IA32_MTRR_FIX16K_A0000: u32 = 0x0000_0259;
const IA32_MTRR_FIX4K_C0000: u32 = 0x0000_0268;
const IA32_MTRR_FIX4K_F8000: u32 = 0x0000_026f;
const IA32_PAT: u32 = 0x0000_0277;
const IA32_MTRR_DEF_TYPE: u32 = 0x0000_02ff;
const IA32_X2APIC_EOI: u32 = 0x0000_080b;
const IA32_EFER: u32 = 0xc000_0080;
const IA32_STAR: u32 = 0xc000_0081;
const IA32_LSTAR: u32 = 0xc000_0082;
const IA32_CSTAR: u32 = 0xc000_0083;
const IA32_FMASK: u32 = 0xc000_0084;
const IA32_FS_BASE: u32 = 0xc000_0100;
const IA32_GS_BASE: u32 = 0xc000_0101;
const IA32_KERNEL_GS_BASE: u32 = 0xc000_0102;

pub fn x86_64_model_specific_register_state(
    operation: RegisterOperation,
    selector: Option<u32>,
) -> Result<StateEffectsEvidence, &'static str> {
    // APIC base and MTRR ranges are modeled as read-only `ControlState` (writes are
    // rejected), while `IA32_FS_BASE`/`GS_BASE`/`KERNEL_GS_BASE` map to `SegmentState`.
    match operation {
        RegisterOperation::ModelSpecificRead => match selector {
            Some(
                IA32_APIC_BASE
                | IA32_MTRRCAP
                | IA32_MTRR_PHYSBASE0..=IA32_MTRR_PHYSMASK9
                | IA32_MTRR_FIX64K_00000
                | IA32_MTRR_FIX16K_80000
                | IA32_MTRR_FIX16K_A0000
                | IA32_MTRR_FIX4K_C0000..=IA32_MTRR_FIX4K_F8000
                | IA32_PAT
                | IA32_MTRR_DEF_TYPE
                | IA32_EFER
                | IA32_STAR
                | IA32_LSTAR
                | IA32_CSTAR
                | IA32_FMASK,
            ) => Ok(StateEffectsEvidence::new(
                RegisterSet::default(),
                RegisterSet::default(),
                MachineStateSet::new([MachineState::ControlState]),
                MachineStateSet::empty(),
            )),
            Some(IA32_FS_BASE | IA32_GS_BASE | IA32_KERNEL_GS_BASE) => {
                Ok(StateEffectsEvidence::new(
                    RegisterSet::default(),
                    RegisterSet::default(),
                    MachineStateSet::new([MachineState::SegmentState]),
                    MachineStateSet::empty(),
                ))
            }
            Some(_) => Err("MSR read selector has no target-defined architectural footprint"),
            None => Err("MSR read selector is not an exact retained u32 constant"),
        },
        RegisterOperation::ModelSpecificWrite => match selector {
            Some(
                IA32_EFER | IA32_PAT | IA32_STAR | IA32_LSTAR | IA32_CSTAR | IA32_FMASK
                | IA32_X2APIC_EOI,
            ) => Ok(StateEffectsEvidence::new(
                RegisterSet::default(),
                RegisterSet::default(),
                MachineStateSet::new([MachineState::ControlState]),
                MachineStateSet::new([MachineState::ControlState]),
            )),
            Some(IA32_FS_BASE | IA32_GS_BASE | IA32_KERNEL_GS_BASE) => {
                Ok(StateEffectsEvidence::new(
                    RegisterSet::default(),
                    RegisterSet::default(),
                    MachineStateSet::new([MachineState::SegmentState]),
                    MachineStateSet::new([MachineState::SegmentState]),
                ))
            }
            Some(_) => Err("MSR write selector has no target-defined architectural footprint"),
            None => Err("MSR write selector is not an exact retained u32 constant"),
        },
        RegisterOperation::CpuPause
        | RegisterOperation::CpuNop
        | RegisterOperation::Aarch64ReadDit
        | RegisterOperation::Aarch64EnableDit
        | RegisterOperation::Aarch64RestoreDit
        | RegisterOperation::Aarch64SpeculationBarrier
        | RegisterOperation::PrefetchRead { .. }
        | RegisterOperation::ProcessorHalt
        | RegisterOperation::SwapGsBase
        | RegisterOperation::InterruptControl(_)
        | RegisterOperation::MemoryFence(_)
        | RegisterOperation::SystemRead(_)
        | RegisterOperation::SystemWrite(_)
        | RegisterOperation::PortRead
        | RegisterOperation::PortWrite
        | RegisterOperation::PortRead16
        | RegisterOperation::PortWrite16
        | RegisterOperation::PortRead32
        | RegisterOperation::PortWrite32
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
        | RegisterOperation::SoftwareInterrupt(_) => {
            Err("MSR architectural footprint requested for another operation")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn models_syscall_and_segment_msr_writes_and_rejects_unmodeled_selectors() {
        for selector in [
            IA32_EFER,
            IA32_STAR,
            IA32_LSTAR,
            IA32_FMASK,
            IA32_X2APIC_EOI,
        ] {
            let state = x86_64_model_specific_register_state(
                RegisterOperation::ModelSpecificWrite,
                Some(selector),
            )
            .unwrap();
            assert_eq!(
                state.machine_state(),
                MachineStateSet::new([MachineState::ControlState])
            );
            assert_eq!(
                state.clobbered_state(),
                MachineStateSet::new([MachineState::ControlState])
            );
        }
        for selector in [IA32_FS_BASE, IA32_GS_BASE, IA32_KERNEL_GS_BASE] {
            let state = x86_64_model_specific_register_state(
                RegisterOperation::ModelSpecificWrite,
                Some(selector),
            )
            .unwrap();
            assert_eq!(
                state.machine_state(),
                MachineStateSet::new([MachineState::SegmentState])
            );
            assert_eq!(
                state.clobbered_state(),
                MachineStateSet::new([MachineState::SegmentState])
            );
        }
        assert!(
            x86_64_model_specific_register_state(
                RegisterOperation::ModelSpecificWrite,
                Some(0xdead_beef),
            )
            .is_err()
        );
        assert!(
            x86_64_model_specific_register_state(RegisterOperation::ModelSpecificWrite, None)
                .is_err()
        );
    }

    #[test]
    fn models_apic_base_and_mtrrs_as_read_only_control_state() {
        for selector in [
            IA32_APIC_BASE,
            IA32_MTRRCAP,
            IA32_MTRR_PHYSBASE0,
            0x0000_0201,
            0x0000_020e,
            0x0000_020f,
            IA32_MTRR_PHYSMASK9,
            IA32_MTRR_FIX64K_00000,
            IA32_MTRR_FIX16K_80000,
            IA32_MTRR_FIX16K_A0000,
            IA32_MTRR_FIX4K_C0000,
            IA32_MTRR_FIX4K_F8000,
            IA32_MTRR_DEF_TYPE,
        ] {
            let state = x86_64_model_specific_register_state(
                RegisterOperation::ModelSpecificRead,
                Some(selector),
            )
            .expect("architectural APIC base or MTRR read must be modeled");
            assert_eq!(
                state.machine_state(),
                MachineStateSet::new([MachineState::ControlState])
            );
            assert_eq!(state.clobbered_state(), MachineStateSet::empty());
            assert!(
                x86_64_model_specific_register_state(
                    RegisterOperation::ModelSpecificWrite,
                    Some(selector),
                )
                .is_err(),
                "APIC base or MTRR write selector {selector:#x} must remain rejected"
            );
        }
        assert!(
            x86_64_model_specific_register_state(
                RegisterOperation::ModelSpecificRead,
                Some(0x0000_0214),
            )
            .is_err()
        );
    }
}
