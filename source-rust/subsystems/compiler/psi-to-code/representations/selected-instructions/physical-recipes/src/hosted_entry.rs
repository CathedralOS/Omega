// Symbolic hosted-entry instruction templates and operations for x86-64 and AArch64 executables.
use calling_conventions::{MachineRegister as R, StateEffectsEvidence};
use machine_code::hosted_entry::{EntrySymbol, HostedEntryMode};
use target::NativeTarget;
pub type HostedEntryProgram<Origin> = crate::PhysicalRecipe<Origin, HostedEntryInstructions>;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86Reference {
    StoreRsp,
    StoreRax,
    LoadRsp,
    LoadRcx,
    Address(R),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FailureCondition {
    Zero,
    NotEqual,
    AboveOrEqual,
}

// Every variant denotes a fixed instruction sequence. Operands that vary with
// the program are separate operation fields, never partially encoded buffers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86Template {
    LinuxArgumentViews,
    AlignStack,
    ObserverFrame,
    EnvironmentArgument,
    OpenFileArguments,
    FifthPointer,
    ObserverStack,
    TestEax,
    CheckEnvironmentExtent,
    CheckFileHandle,
    WriteArguments,
    WindowsExitStatusZero,
    ReturnZero,
    Return,
    LinuxExitZero,
    LinuxUnitExitZero,
    LinuxWriteStart,
    LinuxWriteCheck,
    ObserverSuccess,
    ObserverFailure,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum A64Template {
    LinuxArgumentViews,
    SaveStackLink,
    SwitchStack,
    LoadFd,
    DarwinWrite,
    LinuxWrite,
    CheckWrite,
    DarwinFailure,
    LinuxFailure,
    DarwinComplete,
    LinuxComplete,
    SaveLoaderFrame,
    RestoreLoaderFrame,
    WindowsExitStatusZero,
    ReturnZero,
    LinuxExitZero,
    WindowsSaveLoaderStack,
    WindowsEnvironmentArguments,
    WindowsCheckBool,
    WindowsCheckEnvironmentExtent,
    WindowsOpenFileArguments,
    WindowsCheckFileHandle,
    WindowsStoreHandle,
    WindowsRestoreObserverStack,
    WindowsLoadHandle,
    WindowsWriteArguments,
    WindowsCheckWritten,
    WindowsObserverSuccess,
    WindowsObserverFailure,
    WindowsRestoreAndReturn,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operation {
    MapLinuxStack {
        mapping_bytes: u64,
    },
    X86Fixed(X86Template),
    X86Reference {
        operation: X86Reference,
        destination: EntrySymbol,
        addend: i64,
    },
    X86Initialize {
        destination: EntrySymbol,
        contents: Vec<u8>,
    },
    X86Stack {
        bytes: u8,
        release: bool,
    },
    X86StackConstant {
        offset: u8,
        value: u32,
    },
    X86WriteLength {
        bytes: u32,
        windows: bool,
    },
    X86CompareLength {
        bytes: u32,
        windows: bool,
    },
    Failure(FailureCondition),
    FailureLabel,
    A64Fixed(A64Template),
    A64Address {
        register: u8,
        destination: EntrySymbol,
    },
    A64Initialize {
        destination: EntrySymbol,
        contents: Vec<u8>,
    },
    A64Count {
        register: u8,
        value: u32,
    },
    Call(EntrySymbol),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostedEntryInstructions {
    pub target: NativeTarget,
    pub mode: HostedEntryMode,
    pub operations: Vec<Operation>, // Ordered symbolic entry sequence; encoded later with resolved addresses.
    pub imports: Vec<target::NormalizedForeignLocator>, // Foreign symbols referenced by `Call` or address operations.
    pub effects: StateEffectsEvidence, // Register and state footprint of the entry sequence.
    pub call_overhead: u64, // Stack bytes consumed by the entry wrapper before entering user code.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostedEntryContract {
    pub target: NativeTarget,
    pub mode: HostedEntryMode,
    pub imports: Vec<target::NormalizedForeignLocator>,
    pub effects: StateEffectsEvidence,
}
impl<Origin> HostedEntryProgram<Origin> {
    pub fn into_parts(self) -> (HostedEntryContract, Vec<Operation>) {
        (
            HostedEntryContract {
                target: self.instructions.target,
                mode: self.instructions.mode,
                imports: self.instructions.imports,
                effects: self.instructions.effects,
            },
            self.instructions.operations,
        )
    }
}
impl<Origin> HostedEntryProgram<Origin> {
    pub fn imports(&self) -> &[target::NormalizedForeignLocator] {
        &self.instructions.imports
    }
    pub fn effects(&self) -> &StateEffectsEvidence {
        &self.instructions.effects
    }
    pub fn call_overhead(&self) -> u64 {
        self.instructions.call_overhead
    }
}
