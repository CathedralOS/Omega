// Operation codes and control-service authority requirements for static
// interrupt installation and handler-frame lifecycle primitives.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum StaticInterruptOperation {
    Install,
    Context,
    BeginCompletion,
    FinishCompletion,
    ArrivalFrame,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ControlService {
    Machine,
    Interrupt,
}

impl ControlService {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Machine => "MachineControl",
            Self::Interrupt => "InterruptControl",
        }
    }

    pub const fn identity(self) -> &'static str {
        match self {
            Self::Machine => "toolchain::MachineControl",
            Self::Interrupt => "toolchain::InterruptControl",
        }
    }
}

impl StaticInterruptOperation {
    pub const ALL: [Self; 5] = [
        Self::Install,
        Self::Context,
        Self::BeginCompletion,
        Self::FinishCompletion,
        Self::ArrivalFrame,
    ];

    pub const fn required_service_identity(self) -> Option<&'static str> {
        match self.required_service() {
            Some(service) => Some(service.identity()),
            None => None,
        }
    }

    // Only `Install` mutates the machine's interrupt vector table and therefore
    // requires `MachineControl`; the remaining operations execute within an
    // already-dispatched interrupt handler context.
    pub const fn required_service(self) -> Option<ControlService> {
        match self {
            Self::Install => Some(ControlService::Machine),
            Self::Context | Self::BeginCompletion | Self::FinishCompletion | Self::ArrivalFrame => {
                None
            }
        }
    }

    // @Volatile: numeric codes are persisted in serialized Psi records and must
    // stay in sync with the Psi wire codec.
    pub const fn code(self) -> u8 {
        match self {
            Self::Install => 0,
            Self::Context => 1,
            Self::BeginCompletion => 2,
            Self::FinishCompletion => 3,
            Self::ArrivalFrame => 4,
        }
    }
}
