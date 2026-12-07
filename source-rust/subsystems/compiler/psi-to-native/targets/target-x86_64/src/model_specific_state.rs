//! Architectural state affected by a selected model-specific register.
use calling_conventions::{MachineState, MachineStateSet, RegisterSet, StateEffectsEvidence};
use selected_instructions::RegisterOperation;

const IA32_PAT: u32 = 0x0000_0277;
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
    match operation {
        RegisterOperation::ModelSpecificRead => match selector {
            Some(IA32_EFER | IA32_PAT | IA32_STAR | IA32_LSTAR | IA32_CSTAR | IA32_FMASK) => {
                Ok(StateEffectsEvidence::new(
                    RegisterSet::default(),
                    RegisterSet::default(),
                    MachineStateSet::new([MachineState::ControlState]),
                    MachineStateSet::empty(),
                ))
            }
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
        _ => Err("MSR architectural footprint requested for another operation"),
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
}
