#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum StaticInterruptOperation {
    Install,
    Context,
    BeginCompletion,
    FinishCompletion,
    ArrivalFrame,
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
        match self {
            Self::Install => Some("toolchain::MachineControl"),
            Self::Context | Self::BeginCompletion | Self::FinishCompletion | Self::ArrivalFrame => {
                None
            }
        }
    }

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
