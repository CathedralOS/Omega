// Hosted entry stub bytes, fixups, and Windows receiver import declarations used by object placement.

use calling_conventions::StateEffectsEvidence;
use target::NativeTarget;

// @Volatile: Must stay in sync with the hosted test runner's pipe env var and Win32 API constants.
pub const WINDOWS_OBSERVATION_PIPE_ENV: &[u8] = b"OMEGA_PRIVATE_OBSERVATION_PIPE\0";
pub const WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES: u32 = 128;
pub const WINDOWS_OBSERVATION_GENERIC_WRITE: u32 = 0x4000_0000;
pub const WINDOWS_OBSERVATION_OPEN_EXISTING: u32 = 3;
pub const HOSTED_OBSERVATION_FAILURE_EXIT_CODE: u32 = 200;

// @Volatile: Must stay in sync with `registered_tests::native` and `image_emission::hosted_cohort`.
pub const COHORT_ENTRY_ENV_KEY: &str = "OMEGA_COHORT_ENTRY";
pub const COHORT_ENTRY_ENV_NAME: &[u8] = b"OMEGA_COHORT_ENTRY\0";
pub const COHORT_ENTRY_ENV_PREFIX: &[u8] = b"OMEGA_COHORT_ENTRY=";
pub const COHORT_DISPATCH_FAILURE_EXIT_CODE: u32 = 200;

/// Ordered `kernel32.dll` imports shared by Windows x86-64 and Windows ARM64
/// hosted cohort dispatchers to read and clear `OMEGA_COHORT_ENTRY` and exit.
// @Volatile: Cohort shim import slots address this table by position; do not reorder without updating the encoders.
pub const WINDOWS_COHORT_IMPORTS: [&str; 3] = [
    "GetEnvironmentVariableA",
    "SetEnvironmentVariableA",
    "ExitProcess",
];

pub fn windows_cohort_import_locators(
    target: NativeTarget,
) -> Result<[target::NormalizedForeignLocator; WINDOWS_COHORT_IMPORTS.len()], &'static str> {
    let profile = if target == NativeTarget::windows_x64() {
        target::TargetProfile::WindowsX64
    } else if target == NativeTarget::windows_arm64() {
        target::TargetProfile::WindowsArm64
    } else {
        return Err("Windows cohort imports require a Windows PE target");
    };
    let mut locators = Vec::with_capacity(WINDOWS_COHORT_IMPORTS.len());
    for export in WINDOWS_COHORT_IMPORTS {
        locators.push(
            target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: export.as_bytes().to_vec(),
                },
                profile,
            )
            .map_err(|_| "Windows cohort import locator is invalid")?,
        );
    }
    locators
        .try_into()
        .map_err(|_| "Windows cohort import locator table changed length")
}

pub fn windows_cohort_import_program(
    target: NativeTarget,
) -> Result<crate::import_code::EncodedImportProgram, &'static str> {
    use crate::import_code::{
        EncodedImport, EncodedImportBody, EncodedImportProgram, ImportBodyResources, ImportOperand,
        ImportOperandKind, ImportOperandTarget,
    };
    use calling_conventions::{MachineRegister, MachineState, MachineStateSet, RegisterSet};

    let locators = windows_cohort_import_locators(target)?;
    let state = MachineStateSet::new([MachineState::InstructionPointer]);
    let template = if target == NativeTarget::windows_x64() {
        EncodedImportBody {
            resources: ImportBodyResources {
                effects: StateEffectsEvidence::new(
                    RegisterSet::new([]),
                    RegisterSet::new([]),
                    state,
                    state,
                ),
                local_stack_bytes: 0,
            },
            bytes: vec![0xff, 0x25, 0, 0, 0, 0],
            operands: vec![ImportOperand {
                offset: 2,
                kind: ImportOperandKind::X86Relative32,
                target: ImportOperandTarget::BindingSlot,
            }],
        }
    } else if target == NativeTarget::windows_arm64() {
        let mut bytes = Vec::with_capacity(12);
        for word in [0x9000_0010u32, 0xf940_0210, 0xd61f_0200] {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        EncodedImportBody {
            resources: ImportBodyResources {
                effects: StateEffectsEvidence::new(
                    RegisterSet::new([MachineRegister::Aarch64X(16)]),
                    RegisterSet::new([MachineRegister::Aarch64X(16)]),
                    state,
                    state,
                ),
                local_stack_bytes: 0,
            },
            bytes,
            operands: vec![
                ImportOperand {
                    offset: 0,
                    kind: ImportOperandKind::Aarch64Page21,
                    target: ImportOperandTarget::BindingSlot,
                },
                ImportOperand {
                    offset: 4,
                    kind: ImportOperandKind::Aarch64PageOffset12 { scale: 3 },
                    target: ImportOperandTarget::BindingSlot,
                },
            ],
        }
    } else {
        return Err("Windows cohort import program requires a Windows PE target");
    };
    let imports = locators
        .into_iter()
        .map(|locator| EncodedImport {
            identity: locator.into(),
            body: template.clone(),
        })
        .collect();
    Ok(EncodedImportProgram {
        target,
        resolver: None,
        imports,
    })
}

/// Ordered `kernel32.dll` imports shared by Windows x86-64 and Windows ARM64
/// hosted receiver entries to write private entry RAM observations.
// @Volatile: `EntrySymbol::Import(index)` addresses this table by position; do not reorder without updating the entry encoders.
pub const WINDOWS_RECEIVER_IMPORTS: [&str; 5] = [
    "GetEnvironmentVariableA",
    "CreateFileA",
    "WriteFile",
    "FlushFileBuffers",
    "CloseHandle",
];

pub fn windows_receiver_import_locators(
    target: NativeTarget,
) -> Result<[target::NormalizedForeignLocator; WINDOWS_RECEIVER_IMPORTS.len()], &'static str> {
    let profile = if target == NativeTarget::windows_x64() {
        target::TargetProfile::WindowsX64
    } else if target == NativeTarget::windows_arm64() {
        target::TargetProfile::WindowsArm64
    } else {
        return Err("Windows receiver imports require a Windows PE target");
    };
    let mut locators = Vec::with_capacity(WINDOWS_RECEIVER_IMPORTS.len());
    for export in WINDOWS_RECEIVER_IMPORTS {
        locators.push(
            target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: export.as_bytes().to_vec(),
                },
                profile,
            )
            .map_err(|_| "private entry observer import is invalid")?,
        );
    }
    locators
        .try_into()
        .map_err(|_| "private entry observer import table changed length")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostedEntryMode {
    LoaderStack,
    LinuxArguments,
    OwnedStack,
    Receiver,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntrySymbol {
    Scratch,
    StackTop,
    PrivateRam(usize),
    ObservationHeader(usize),
    Body,
    Import(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryFixupKind {
    X86Relative32,
    Aarch64Branch26,
    Aarch64Page21,
    Aarch64PageOffset12,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryFixup {
    pub offset: usize, // Byte offset within `EncodedHostedEntry::bytes` to patch.
    pub destination: EntrySymbol,
    pub addend: i64,
    pub kind: EntryFixupKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedHostedEntry {
    pub target: NativeTarget,
    pub mode: HostedEntryMode,
    pub bytes: Vec<u8>,
    pub fixups: Vec<EntryFixup>,
    pub imports: Vec<target::NormalizedForeignLocator>,
    pub effects: StateEffectsEvidence,
    pub call_overhead: u64,
}

/// Linux process entry either inherits the initial stack or maps a guarded
/// replacement. The mapping includes the inaccessible low 64 KiB (a whole
/// number of pages on both x86-64 and AArch64, including 64 KiB kernels).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinuxStack {
    Initial,
    Mapped { mapping_bytes: u64 },
}

impl LinuxStack {
    pub const GUARD: u64 = 65536;

    /// The foreign contribution remains a hosted obligation. Give it at
    /// least the original loader budget even at peak Omega frame occupancy.
    pub fn plan(target: NativeTarget, frames: u64, adapter: u64, hosted: bool) -> Option<Self> {
        if target != NativeTarget::linux_x64() && target != NativeTarget::linux_arm64() {
            return None;
        }
        let needed = frames.checked_add(adapter)?;
        let supply = target.loader_stack_supply_bytes(needed)?;
        let minimum = needed.checked_add(target::LOADER_STACK_HEADROOM_BYTES)?;
        if minimum <= supply {
            return Some(Self::Initial);
        }
        let usable = if hosted {
            needed.checked_add(supply)?
        } else {
            minimum
        };
        let mapping_bytes = usable
            .checked_add(Self::GUARD)?
            .checked_next_multiple_of(Self::GUARD)?;
        (mapping_bytes <= i64::MAX as u64).then_some(Self::Mapped { mapping_bytes })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cohort_selector_env_constants_agree() {
        assert_eq!(
            COHORT_ENTRY_ENV_NAME,
            format!("{COHORT_ENTRY_ENV_KEY}\0").as_bytes()
        );
        assert_eq!(
            COHORT_ENTRY_ENV_PREFIX,
            format!("{COHORT_ENTRY_ENV_KEY}=").as_bytes()
        );
    }

    #[test]
    fn windows_cohort_import_program_supports_only_windows_pe_targets() {
        for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
            let program = windows_cohort_import_program(target).expect("Windows PE imports");
            assert_eq!(program.target, target);
            assert!(program.resolver.is_none());
            assert_eq!(program.imports.len(), WINDOWS_COHORT_IMPORTS.len());
        }
        assert!(windows_cohort_import_program(NativeTarget::macos_arm64()).is_err());
        assert!(windows_cohort_import_program(NativeTarget::linux_x64()).is_err());
    }
}
