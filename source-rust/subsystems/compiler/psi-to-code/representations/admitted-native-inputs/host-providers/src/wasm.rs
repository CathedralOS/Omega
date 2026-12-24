//! Host ABI identities for imported WebAssembly functions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WasiP2Interface {
    IoError,
    IoPoll,
    IoStreams,
    ClocksWallClock,
    ClocksMonotonicClock,
    CliExit,
    CliEnvironment,
    CliStdin,
    CliStdout,
    CliStderr,
    FilesystemTypes,
    FilesystemPreopens,
}

impl WasiP2Interface {
    pub const COUNT: usize = 12;

    pub const ALL: [Self; Self::COUNT] = [
        Self::IoError,
        Self::IoPoll,
        Self::IoStreams,
        Self::ClocksWallClock,
        Self::ClocksMonotonicClock,
        Self::CliExit,
        Self::CliEnvironment,
        Self::CliStdin,
        Self::CliStdout,
        Self::CliStderr,
        Self::FilesystemTypes,
        Self::FilesystemPreopens,
    ];

    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }

    #[inline]
    pub const fn bit(self) -> u16 {
        1u16 << (self as u8)
    }

    pub fn from_module_name(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|interface| interface.interface_name() == name)
    }

    pub fn interface_name(self) -> &'static str {
        match self {
            Self::IoError => "wasi:io/error@0.2.0",
            Self::IoPoll => "wasi:io/poll@0.2.0",
            Self::IoStreams => "wasi:io/streams@0.2.0",
            Self::ClocksWallClock => "wasi:clocks/wall-clock@0.2.0",
            Self::ClocksMonotonicClock => "wasi:clocks/monotonic-clock@0.2.0",
            Self::CliExit => "wasi:cli/exit@0.2.0",
            Self::CliEnvironment => "wasi:cli/environment@0.2.0",
            Self::CliStdin => "wasi:cli/stdin@0.2.0",
            Self::CliStdout => "wasi:cli/stdout@0.2.0",
            Self::CliStderr => "wasi:cli/stderr@0.2.0",
            Self::FilesystemTypes => "wasi:filesystem/types@0.2.0",
            Self::FilesystemPreopens => "wasi:filesystem/preopens@0.2.0",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct WasmProvider {
    pub interface: Option<WasiP2Interface>,
    pub process_exit: Option<ProcessExit>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProcessExit {
    Preview1,
    Unstable,
}

impl WasmProvider {
    pub fn for_import(module: &str, name: &str) -> Self {
        let process_exit = match (module, name) {
            ("wasi_snapshot_preview1", "proc_exit") => Some(ProcessExit::Preview1),
            ("wasi_unstable", "proc_exit") => Some(ProcessExit::Unstable),
            _ => None,
        };
        Self {
            interface: WasiP2Interface::from_module_name(module),
            process_exit,
        }
    }
}

use semantic_vocabulary::{BoundaryMachineId, ScalarType};
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackImport {
    pub boundary: BoundaryMachineId,
    pub module: std::sync::Arc<str>,
    pub name: std::sync::Arc<str>,
    pub provider: WasmProvider,
    pub parameters: Vec<StackParameter>,
    pub result: Option<ScalarType>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackParameter {
    Scalar(ScalarType),
    Address,
}
