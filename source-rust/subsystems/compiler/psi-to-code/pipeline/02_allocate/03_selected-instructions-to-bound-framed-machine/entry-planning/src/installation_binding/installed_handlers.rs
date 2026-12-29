// Support submodule for `installation_binding`: defines the error and
// measurement wrapper types shared by streamed installed-handler measurement.
use std::sync::Arc;

use installation_conditions::InstalledInterruptStackRequirement;

#[derive(Debug)]
pub enum Error {
    Mismatch(&'static str),
    Overflow,
    InstalledFaultSurface {
        machine: semantic_vocabulary::MachineId,
        instruction: selected_instructions::SelectedInstructionId,
        detail: Arc<str>,
    },
    Memory(installation_admission::ram::Error),
    Selected(installation_admission::selected::Error),
    Cpu(installation_admission::cpu::Error),
    Demand(machine_code::physical_stack::StackDemandError),
}
impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) => formatter.write_str(reason),
            Self::Overflow => {
                formatter.write_str("shared object coordinate exceeds supported size")
            }
            Self::InstalledFaultSurface {
                machine,
                instruction,
                detail,
            } => write!(
                formatter,
                "installed handler {machine:?} instruction {instruction:?} has no software-fault exclusion: {detail}"
            ),
            Self::Memory(error) => error.fmt(formatter),
            Self::Selected(error) => error.fmt(formatter),
            Self::Cpu(error) => error.fmt(formatter),
            Self::Demand(error) => {
                write!(formatter, "compiler-private function custody: {error:?}")
            }
        }
    }
}
impl std::error::Error for Error {}

/// A physical measurement of this admitted private handler before arrival composition.
#[derive(Debug, Clone)]
pub struct MeasuredInstalledHandler(pub(crate) InstalledInterruptStackRequirement);
impl MeasuredInstalledHandler {
    pub fn requirement(&self) -> &InstalledInterruptStackRequirement {
        &self.0
    }
    pub fn into_requirement(self) -> InstalledInterruptStackRequirement {
        self.0
    }
}
