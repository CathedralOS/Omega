#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ForeignLocatorCandidate {
    PeByName {
        library: Vec<u8>,
        export: Vec<u8>,
    },
    PeByOrdinal {
        library: Vec<u8>,
        ordinal: u16,
    },
    ElfVersioned {
        object: Vec<u8>,
        symbol: Vec<u8>,
        version: Vec<u8>,
    },
    MachODylibSymbol {
        install_name: Vec<u8>,
        symbol: Vec<u8>,
    },
    WasmImport {
        module: Vec<u8>,
        name: Vec<u8>,
    },
}

impl ForeignLocatorCandidate {
    pub const fn case_name(&self) -> &'static str {
        match self {
            Self::PeByName { .. } => "PeByName",
            Self::PeByOrdinal { .. } => "PeByOrdinal",
            Self::ElfVersioned { .. } => "ElfVersioned",
            Self::MachODylibSymbol { .. } => "MachODylibSymbol",
            Self::WasmImport { .. } => "WasmImport",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum NativeBindingLocator {
    Import(ForeignLocatorCandidate),
    Syscall { number: u64 },
    FunctionField(Box<crate::FunctionFieldBinding>),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ForeignExportCandidate {
    PeByName {
        export: Vec<u8>,
        section: Vec<u8>,
    },
    PeByOrdinal {
        ordinal: u16,
        export: Vec<u8>,
        section: Vec<u8>,
    },
    ElfVersioned {
        symbol: Vec<u8>,
        version: Vec<u8>,
        section: Vec<u8>,
    },
    MachOSymbol {
        symbol: Vec<u8>,
        section: Vec<u8>,
    },
    WasmExport {
        name: Vec<u8>,
    },
}

impl ForeignExportCandidate {
    pub const fn case_name(&self) -> &'static str {
        match self {
            Self::PeByName { .. } => "PeByName",
            Self::PeByOrdinal { .. } => "PeByOrdinal",
            Self::ElfVersioned { .. } => "ElfVersioned",
            Self::MachOSymbol { .. } => "MachOSymbol",
            Self::WasmExport { .. } => "WasmExport",
        }
    }
}
