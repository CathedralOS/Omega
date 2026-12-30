// Plan the low-level hosted entry instruction sequence, required OS imports,
// call stack overhead, and conservative register/state effects for a hosted binary.
//
// Each `HostedEntryMode` maps to a target-specific sequence of `Operation`s:
// `LoaderStack` invokes the body on the selected process stack (and exits via
// `ExitProcess` on Windows so lingering worker threads cannot keep the process
// alive); `LinuxArguments` prepends Linux initial-stack argv/envp extraction;
// `OwnedStack` switches to a private BSS stack and restores the loader stack
// before terminating; and `Receiver` initializes per-parameter private RAM buffers, permutes
// their addresses into ABI argument registers according to `runtime_position`,
// invokes the body, and streams each buffer plus its observation header to stdout
// (via raw syscalls on Linux/Darwin or imported Win32 file APIs on Windows).
//
// Only targets with a catalogued hosted application entry (`supports_unit_entry`)
// are accepted. Receiver parameter counts are capped by the target's register
// window (`MAX_RUNTIME_SLOTS`: 8 on AArch64, 6 on Linux x86-64, 5 on Windows x86-64
// where the fifth pointer spills through `FifthPointer`).
//
// Unit tests for Windows ARM64 register preservation, loader exit sequences, and
// `runtime_order` permutations live in `tests.rs` and `runtime_order_tests` below.
use calling_conventions::{
    MachineRegister as R, MachineState as S, MachineStateSet, RegisterSet, StateEffectsEvidence,
};
use target::{Architecture, NativeTarget, ObjectFormat};

use machine_code::hosted_entry::{EntrySymbol, HostedEntryMode};
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiverStorage {
    pub contents: Vec<u8>, // Initial private RAM bytes copied before calling the body and observed after return.
    pub observation_header: Vec<u8>, // Framing header emitted immediately before `contents` in the observation stream.
    pub runtime_position: u32, // Zero-based ABI parameter ordinal (must form a permutation of `0..storage.len()`).
}

use physical_recipes::hosted_entry as recipes;
use recipes::HostedEntryInstructions;
pub use recipes::{A64Template, FailureCondition, Operation, X86Reference, X86Template};
pub type HostedEntryProgram = recipes::HostedEntryProgram<crate::PhysicalRecipeOrigin>;

#[cfg(any(test, feature = "test-support"))]
pub fn plan_hosted_entry(
    target: NativeTarget,
    mode: HostedEntryMode,
    storage: &[ReceiverStorage],
) -> Result<HostedEntryProgram, &'static str> {
    plan_with_stack(target, mode, storage, None)
}

pub(super) fn plan_with_stack(
    target: NativeTarget,
    mode: HostedEntryMode,
    storage: &[ReceiverStorage],
    stack: Option<machine_code::hosted_entry::LinuxStack>,
) -> Result<HostedEntryProgram, &'static str> {
    if (stack.is_some()
        && !matches!(
            mode,
            HostedEntryMode::LoaderStack | HostedEntryMode::LinuxArguments
        ))
        || !crate::hosted_program::supports_unit_entry(target)
        || mode != HostedEntryMode::Receiver && !storage.is_empty()
        || mode == HostedEntryMode::Receiver && storage.is_empty()
    {
        return Err("hosted entry has an unsupported target or storage mode");
    }
    let mut operations = Vec::new();
    let mut imports = Vec::new();
    let call_overhead = match mode {
        HostedEntryMode::LoaderStack | HostedEntryMode::LinuxArguments => {
            loader_call_overhead(target, mode)
        }
        HostedEntryMode::Receiver if target == NativeTarget::windows_x64() => 72,
        HostedEntryMode::OwnedStack if target == NativeTarget::windows_x64() => 40,
        HostedEntryMode::OwnedStack | HostedEntryMode::Receiver
            if target.architecture == Architecture::X86_64 =>
        {
            8
        }
        HostedEntryMode::OwnedStack | HostedEntryMode::Receiver => 0,
    };
    match mode {
        HostedEntryMode::LoaderStack | HostedEntryMode::LinuxArguments => {
            if mode == HostedEntryMode::LinuxArguments {
                operations.push(if target == NativeTarget::linux_x64() {
                    Operation::X86Fixed(X86Template::LinuxArgumentViews)
                } else if target == NativeTarget::linux_arm64() {
                    Operation::A64Fixed(A64Template::LinuxArgumentViews)
                } else {
                    return Err("kernel argument views require the Linux initial-stack ABI");
                });
            }
            if let Some(machine_code::hosted_entry::LinuxStack::Mapped { mapping_bytes }) = stack {
                operations.push(Operation::MapLinuxStack { mapping_bytes });
            }
            plan_loader(target, &mut operations, &mut imports)?;
        }
        HostedEntryMode::OwnedStack if target.architecture == Architecture::X86_64 => {
            reference(
                &mut operations,
                X86Reference::StoreRsp,
                EntrySymbol::Scratch,
                0,
            );
            reference(
                &mut operations,
                X86Reference::Address(R::X86Rsp),
                EntrySymbol::StackTop,
                0,
            );
            if target == NativeTarget::windows_x64() {
                operations.push(Operation::X86Stack {
                    bytes: 32,
                    release: false,
                });
            }
            operations.push(Operation::Call(EntrySymbol::Body));
            reference(
                &mut operations,
                X86Reference::LoadRsp,
                EntrySymbol::Scratch,
                0,
            );
            if let Some(exit) = target_vocabulary::CompilerImport::process_exit_for_target(target) {
                // The restored loader stack needs its own aligned Win64 call frame.
                operations.push(Operation::X86Stack {
                    bytes: 40,
                    release: false,
                });
                plan_windows_exit(target, exit, &mut operations, &mut imports);
            } else {
                operations.push(Operation::X86Fixed(
                    if target == NativeTarget::linux_x64() {
                        X86Template::LinuxUnitExitZero
                    } else {
                        X86Template::ReturnZero
                    },
                ));
            }
        }
        HostedEntryMode::Receiver if target == NativeTarget::windows_arm64() => {
            plan_windows_aarch64(storage, &mut operations, &mut imports)?
        }
        HostedEntryMode::OwnedStack | HostedEntryMode::Receiver
            if target.architecture == Architecture::Aarch64 =>
        {
            plan_aarch64(target, storage, &mut operations, &mut imports)?
        }
        HostedEntryMode::Receiver if target == NativeTarget::windows_x64() => {
            plan_windows(storage, &mut operations, &mut imports)?
        }
        HostedEntryMode::Receiver if target == NativeTarget::linux_x64() => {
            plan_linux(storage, &mut operations)?
        }
        HostedEntryMode::OwnedStack | HostedEntryMode::Receiver => {
            return Err("hosted entry has no physical program for its selected target");
        }
    }
    let effects = operation_effects(target.architecture, &operations);
    Ok(HostedEntryProgram::from_planner(
        crate::PhysicalRecipeOrigin(()),
        HostedEntryInstructions {
            target,
            mode,
            operations,
            imports,
            effects,
            call_overhead,
        },
    ))
}

// The CLI descriptor pair lives on the arrival stack. Keep its existing
// allowance and include the return address pushed by a Linux x86 CALL.
pub(super) fn loader_call_overhead(target: NativeTarget, mode: HostedEntryMode) -> u64 {
    let arguments = if mode == HostedEntryMode::LinuxArguments {
        16
    } else {
        0
    };
    arguments
        + if target == NativeTarget::linux_x64() {
            8
        } else {
            0
        }
}

const MAX_RUNTIME_SLOTS: usize = 8;

struct RuntimeOrder {
    slots: [usize; MAX_RUNTIME_SLOTS], // Maps ABI parameter ordinal -> index in `storage`; unused entries hold `usize::MAX`.
    len: usize,                        // Active prefix length in `slots` (equals `storage.len()`).
}

impl RuntimeOrder {
    fn as_slice(&self) -> &[usize] {
        &self.slots[..self.len]
    }
}

fn runtime_order(
    storage: &[ReceiverStorage],
    maximum: usize,
) -> Result<RuntimeOrder, &'static str> {
    if storage.len() > maximum || maximum > MAX_RUNTIME_SLOTS {
        return Err("hosted receiver exceeds its admitted parameter registers");
    }
    let mut slots = [usize::MAX; MAX_RUNTIME_SLOTS];
    for (index, row) in storage.iter().enumerate() {
        let position = row.runtime_position as usize;
        if position >= storage.len() {
            return Err("hosted receiver parameter is outside its telescope");
        }
        if slots[position] != usize::MAX {
            return Err("hosted receiver repeats a parameter");
        }
        slots[position] = index;
    }
    Ok(RuntimeOrder {
        slots,
        len: storage.len(),
    })
}

fn reference(
    operations: &mut Vec<Operation>,
    operation: X86Reference,
    destination: EntrySymbol,
    addend: i64,
) {
    operations.push(Operation::X86Reference {
        operation,
        destination,
        addend,
    });
}

/// Linux enters an ELF program with no return address.
fn returns_to_loader(target: NativeTarget) -> bool {
    target.object_format != ObjectFormat::Elf
}

fn plan_loader(
    target: NativeTarget,
    operations: &mut Vec<Operation>,
    imports: &mut Vec<target::NormalizedForeignLocator>,
) -> Result<(), &'static str> {
    if let Some(exit) = target_vocabulary::CompilerImport::process_exit_for_target(target) {
        // Reuse the aligned call frame for the body and process exit.
        operations.push(if target.architecture == Architecture::X86_64 {
            Operation::X86Stack {
                bytes: 40,
                release: false,
            }
        } else {
            Operation::A64Fixed(A64Template::SaveLoaderFrame)
        });
        operations.push(Operation::Call(EntrySymbol::Body));
        plan_windows_exit(target, exit, operations, imports);
        return Ok(());
    }
    if target.architecture == Architecture::Aarch64 {
        let returning = returns_to_loader(target);
        if returning {
            operations.push(Operation::A64Fixed(A64Template::SaveLoaderFrame));
        }
        operations.push(Operation::Call(EntrySymbol::Body));
        if returning {
            operations.push(Operation::A64Fixed(A64Template::RestoreLoaderFrame));
            operations.push(Operation::A64Fixed(A64Template::ReturnZero));
        } else {
            operations.push(Operation::A64Fixed(A64Template::LinuxExitZero));
        }
    } else {
        let bytes = if target == NativeTarget::macos_x64() {
            8
        } else {
            0
        };
        if bytes != 0 {
            operations.push(Operation::X86Stack {
                bytes,
                release: false,
            });
        }
        operations.push(Operation::Call(EntrySymbol::Body));
        if bytes != 0 {
            operations.push(Operation::X86Stack {
                bytes,
                release: true,
            });
        }
        operations.push(Operation::X86Fixed(
            if target == NativeTarget::linux_x64() {
                X86Template::LinuxUnitExitZero
            } else {
                X86Template::ReturnZero
            },
        ));
    }
    Ok(())
}

// A raw PE entry returns from just the primary thread. Even an independent
// component import can leave loader workers alive after the body returns.
fn plan_windows_exit(
    target: NativeTarget,
    exit: target_vocabulary::CompilerImport,
    operations: &mut Vec<Operation>,
    imports: &mut Vec<target::NormalizedForeignLocator>,
) {
    let destination = EntrySymbol::Import(imports.len());
    imports.push(exit.locator().clone());
    operations.push(if target.architecture == Architecture::X86_64 {
        Operation::X86Fixed(X86Template::WindowsExitStatusZero)
    } else {
        Operation::A64Fixed(A64Template::WindowsExitStatusZero)
    });
    operations.push(Operation::Call(destination));
}

fn plan_aarch64(
    target: NativeTarget,
    storage: &[ReceiverStorage],
    operations: &mut Vec<Operation>,
    imports: &mut Vec<target::NormalizedForeignLocator>,
) -> Result<(), &'static str> {
    let darwin = target == NativeTarget::macos_arm64();
    if !darwin && target != NativeTarget::linux_arm64() && !storage.is_empty() {
        // Receiver output writes use Darwin and Linux system calls; a Windows
        // program must write through an imported function instead.
        return Err("hosted receiver output has no physical program for this AArch64 target");
    }
    operations.push(Operation::A64Address {
        register: 9,
        destination: EntrySymbol::Scratch,
    });
    operations.push(Operation::A64Fixed(A64Template::SaveStackLink));
    operations.push(Operation::A64Address {
        register: 10,
        destination: EntrySymbol::StackTop,
    });
    operations.push(Operation::A64Fixed(A64Template::SwitchStack));
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::A64Initialize {
            destination: EntrySymbol::PrivateRam(index),
            contents: row.contents.clone(),
        });
    }
    for (register, index) in runtime_order(storage, 8)?
        .as_slice()
        .iter()
        .copied()
        .enumerate()
    {
        operations.push(Operation::A64Address {
            register: register as u8,
            destination: EntrySymbol::PrivateRam(index),
        });
    }
    operations.push(Operation::Call(EntrySymbol::Body));
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::A64Initialize {
            destination: EntrySymbol::ObservationHeader(index),
            contents: row.observation_header.clone(),
        });
        for (destination, length) in [
            (
                EntrySymbol::ObservationHeader(index),
                row.observation_header.len(),
            ),
            (EntrySymbol::PrivateRam(index), row.contents.len()),
        ] {
            let value = u32::try_from(length).map_err(|_| "hosted observation exceeds u32")?;
            operations.push(Operation::A64Fixed(A64Template::LoadFd));
            operations.push(Operation::A64Address {
                register: 1,
                destination,
            });
            operations.push(Operation::A64Count { register: 2, value });
            operations.push(Operation::A64Fixed(if darwin {
                A64Template::DarwinWrite
            } else {
                A64Template::LinuxWrite
            }));
            operations.push(Operation::A64Count { register: 9, value });
            operations.push(Operation::A64Fixed(A64Template::CheckWrite));
            operations.push(Operation::A64Fixed(if darwin {
                A64Template::DarwinFailure
            } else {
                A64Template::LinuxFailure
            }));
        }
    }
    operations.push(Operation::A64Address {
        register: 9,
        destination: EntrySymbol::Scratch,
    });
    if let Some(exit) = target_vocabulary::CompilerImport::process_exit_for_target(target) {
        // SaveStackLink stores the original SP in the first scratch word.
        operations.push(Operation::A64Fixed(
            A64Template::WindowsRestoreObserverStack,
        ));
        plan_windows_exit(target, exit, operations, imports);
    } else {
        operations.push(Operation::A64Fixed(if returns_to_loader(target) {
            A64Template::DarwinComplete
        } else {
            A64Template::LinuxComplete
        }));
    }
    Ok(())
}

fn plan_linux(
    storage: &[ReceiverStorage],
    operations: &mut Vec<Operation>,
) -> Result<(), &'static str> {
    reference(operations, X86Reference::StoreRsp, EntrySymbol::Scratch, 0);
    reference(
        operations,
        X86Reference::Address(R::X86Rsp),
        EntrySymbol::StackTop,
        0,
    );
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::X86Initialize {
            destination: EntrySymbol::PrivateRam(index),
            contents: row.contents.clone(),
        });
    }
    for (ordinal, index) in runtime_order(storage, 6)?
        .as_slice()
        .iter()
        .copied()
        .enumerate()
    {
        reference(
            operations,
            X86Reference::Address(
                [
                    R::X86Rdi,
                    R::X86Rsi,
                    R::X86Rdx,
                    R::X86Rcx,
                    R::X86R8,
                    R::X86R9,
                ][ordinal],
            ),
            EntrySymbol::PrivateRam(index),
            0,
        );
    }
    operations.push(Operation::Call(EntrySymbol::Body));
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::X86Initialize {
            destination: EntrySymbol::ObservationHeader(index),
            contents: row.observation_header.clone(),
        });
        for (destination, length) in [
            (
                EntrySymbol::ObservationHeader(index),
                row.observation_header.len(),
            ),
            (EntrySymbol::PrivateRam(index), row.contents.len()),
        ] {
            let bytes = u32::try_from(length).map_err(|_| "hosted observation exceeds u32")?;
            operations.push(Operation::X86Fixed(X86Template::LinuxWriteStart));
            reference(operations, X86Reference::Address(R::X86Rsi), destination, 0);
            operations.push(Operation::X86WriteLength {
                bytes,
                windows: false,
            });
            operations.push(Operation::X86CompareLength {
                bytes,
                windows: false,
            });
            operations.push(Operation::X86Fixed(X86Template::LinuxWriteCheck));
        }
    }
    operations.push(Operation::X86Fixed(X86Template::LinuxExitZero));
    Ok(())
}

fn plan_windows_aarch64(
    storage: &[ReceiverStorage],
    operations: &mut Vec<Operation>,
    imports: &mut Vec<target::NormalizedForeignLocator>,
) -> Result<(), &'static str> {
    imports.extend(machine_code::hosted_entry::windows_receiver_import_locators(
        NativeTarget::windows_arm64(),
    )?);
    operations.push(Operation::A64Fixed(A64Template::SaveLoaderFrame));
    operations.push(Operation::A64Address {
        register: 9,
        destination: EntrySymbol::Scratch,
    });
    operations.push(Operation::A64Fixed(A64Template::WindowsSaveLoaderStack));
    operations.push(Operation::A64Fixed(
        A64Template::WindowsEnvironmentArguments,
    ));
    operations.push(Operation::Call(EntrySymbol::Import(0)));
    operations.push(Operation::A64Fixed(A64Template::WindowsCheckBool));
    operations.push(Operation::Failure(FailureCondition::Zero));
    operations.push(Operation::A64Fixed(
        A64Template::WindowsCheckEnvironmentExtent,
    ));
    operations.push(Operation::Failure(FailureCondition::AboveOrEqual));
    operations.push(Operation::A64Fixed(A64Template::WindowsOpenFileArguments));
    operations.push(Operation::Call(EntrySymbol::Import(1)));
    operations.push(Operation::A64Fixed(A64Template::WindowsCheckFileHandle));
    operations.push(Operation::Failure(FailureCondition::Zero));
    operations.push(Operation::A64Address {
        register: 9,
        destination: EntrySymbol::Scratch,
    });
    operations.push(Operation::A64Fixed(A64Template::WindowsStoreHandle));
    operations.push(Operation::A64Address {
        register: 10,
        destination: EntrySymbol::StackTop,
    });
    operations.push(Operation::A64Fixed(A64Template::SwitchStack));
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::A64Initialize {
            destination: EntrySymbol::PrivateRam(index),
            contents: row.contents.clone(),
        });
    }
    for (register, index) in runtime_order(storage, 8)?
        .as_slice()
        .iter()
        .copied()
        .enumerate()
    {
        operations.push(Operation::A64Address {
            register: register as u8,
            destination: EntrySymbol::PrivateRam(index),
        });
    }
    operations.push(Operation::Call(EntrySymbol::Body));
    operations.push(Operation::A64Address {
        register: 9,
        destination: EntrySymbol::Scratch,
    });
    operations.push(Operation::A64Fixed(
        A64Template::WindowsRestoreObserverStack,
    ));
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::A64Initialize {
            destination: EntrySymbol::ObservationHeader(index),
            contents: row.observation_header.clone(),
        });
        for (destination, length) in [
            (
                EntrySymbol::ObservationHeader(index),
                row.observation_header.len(),
            ),
            (EntrySymbol::PrivateRam(index), row.contents.len()),
        ] {
            let value = u32::try_from(length).map_err(|_| "hosted observation exceeds u32")?;
            operations.push(Operation::A64Address {
                register: 9,
                destination: EntrySymbol::Scratch,
            });
            operations.push(Operation::A64Fixed(A64Template::WindowsLoadHandle));
            operations.push(Operation::A64Address {
                register: 1,
                destination,
            });
            operations.push(Operation::A64Count { register: 2, value });
            operations.push(Operation::A64Fixed(A64Template::WindowsWriteArguments));
            operations.push(Operation::Call(EntrySymbol::Import(2)));
            operations.push(Operation::A64Fixed(A64Template::WindowsCheckBool));
            operations.push(Operation::Failure(FailureCondition::Zero));
            operations.push(Operation::A64Count {
                register: 10,
                value,
            });
            operations.push(Operation::A64Fixed(A64Template::WindowsCheckWritten));
            operations.push(Operation::Failure(FailureCondition::NotEqual));
        }
    }
    for index in [3, 4] {
        operations.push(Operation::A64Address {
            register: 9,
            destination: EntrySymbol::Scratch,
        });
        operations.push(Operation::A64Fixed(A64Template::WindowsLoadHandle));
        operations.push(Operation::Call(EntrySymbol::Import(index)));
        operations.push(Operation::A64Fixed(A64Template::WindowsCheckBool));
        operations.push(Operation::Failure(FailureCondition::Zero));
    }
    operations.push(Operation::A64Fixed(A64Template::WindowsObserverSuccess));
    operations.push(Operation::FailureLabel);
    operations.push(Operation::A64Fixed(A64Template::WindowsObserverFailure));
    operations.push(Operation::A64Address {
        register: 9,
        destination: EntrySymbol::Scratch,
    });
    operations.push(Operation::A64Fixed(A64Template::WindowsRestoreAndReturn));
    Ok(())
}

fn plan_windows(
    storage: &[ReceiverStorage],
    operations: &mut Vec<Operation>,
    imports: &mut Vec<target::NormalizedForeignLocator>,
) -> Result<(), &'static str> {
    imports.extend(
        machine_code::hosted_entry::windows_receiver_import_locators(NativeTarget::windows_x64())?,
    );
    reference(operations, X86Reference::StoreRsp, EntrySymbol::Scratch, 0);
    operations.push(Operation::X86Fixed(X86Template::AlignStack));
    operations.push(Operation::X86Fixed(X86Template::ObserverFrame));
    operations.push(Operation::X86Fixed(X86Template::EnvironmentArgument));
    operations.push(Operation::Call(EntrySymbol::Import(0)));
    operations.push(Operation::X86Fixed(X86Template::TestEax));
    operations.push(Operation::Failure(FailureCondition::Zero));
    operations.push(Operation::X86Fixed(X86Template::CheckEnvironmentExtent));
    operations.push(Operation::Failure(FailureCondition::AboveOrEqual));
    operations.push(Operation::X86Fixed(X86Template::OpenFileArguments));
    for (offset, value) in [
        (
            32,
            machine_code::hosted_entry::WINDOWS_OBSERVATION_OPEN_EXISTING,
        ),
        (40, 0),
        (48, 0),
    ] {
        operations.push(Operation::X86StackConstant { offset, value });
    }
    operations.push(Operation::Call(EntrySymbol::Import(1)));
    operations.push(Operation::X86Fixed(X86Template::CheckFileHandle));
    operations.push(Operation::Failure(FailureCondition::Zero));
    reference(operations, X86Reference::StoreRax, EntrySymbol::Scratch, 8);
    reference(
        operations,
        X86Reference::Address(R::X86Rsp),
        EntrySymbol::StackTop,
        0,
    );
    operations.push(Operation::X86Stack {
        bytes: 64,
        release: false,
    });
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::X86Initialize {
            destination: EntrySymbol::PrivateRam(index),
            contents: row.contents.clone(),
        });
    }
    for (ordinal, index) in runtime_order(storage, 5)?
        .as_slice()
        .iter()
        .copied()
        .enumerate()
    {
        reference(
            operations,
            X86Reference::Address([R::X86Rcx, R::X86Rdx, R::X86R8, R::X86R9, R::X86Rax][ordinal]),
            EntrySymbol::PrivateRam(index),
            0,
        );
        if ordinal == 4 {
            operations.push(Operation::X86Fixed(X86Template::FifthPointer));
        }
    }
    operations.push(Operation::Call(EntrySymbol::Body));
    reference(operations, X86Reference::LoadRsp, EntrySymbol::Scratch, 0);
    operations.push(Operation::X86Fixed(X86Template::ObserverStack));
    for (index, row) in storage.iter().enumerate() {
        operations.push(Operation::X86Initialize {
            destination: EntrySymbol::ObservationHeader(index),
            contents: row.observation_header.clone(),
        });
        for (destination, length) in [
            (
                EntrySymbol::ObservationHeader(index),
                row.observation_header.len(),
            ),
            (EntrySymbol::PrivateRam(index), row.contents.len()),
        ] {
            reference(operations, X86Reference::LoadRcx, EntrySymbol::Scratch, 8);
            reference(operations, X86Reference::Address(R::X86Rdx), destination, 0);
            let bytes = u32::try_from(length).map_err(|_| "hosted observation exceeds u32")?;
            operations.push(Operation::X86WriteLength {
                bytes,
                windows: true,
            });
            operations.push(Operation::X86Fixed(X86Template::WriteArguments));
            operations.push(Operation::Call(EntrySymbol::Import(2)));
            operations.push(Operation::X86Fixed(X86Template::TestEax));
            operations.push(Operation::Failure(FailureCondition::Zero));
            operations.push(Operation::X86CompareLength {
                bytes,
                windows: true,
            });
            operations.push(Operation::Failure(FailureCondition::NotEqual));
        }
    }
    for index in [3, 4] {
        reference(operations, X86Reference::LoadRcx, EntrySymbol::Scratch, 8);
        operations.push(Operation::Call(EntrySymbol::Import(index)));
        operations.push(Operation::X86Fixed(X86Template::TestEax));
        operations.push(Operation::Failure(FailureCondition::Zero));
    }
    operations.push(Operation::X86Fixed(X86Template::ObserverSuccess));
    operations.push(Operation::FailureLabel);
    operations.push(Operation::X86Fixed(X86Template::ObserverFailure));
    reference(operations, X86Reference::LoadRsp, EntrySymbol::Scratch, 0);
    operations.push(Operation::X86Fixed(X86Template::Return));
    Ok(())
}

fn add_state(set: &mut MachineStateSet, state: S) {
    *set = set.union(MachineStateSet::new([state]));
}

fn add_states(set: &mut MachineStateSet, states: [S; 2]) {
    *set = set.union(MachineStateSet::new(states));
}

fn operation_effects(architecture: Architecture, operations: &[Operation]) -> StateEffectsEvidence {
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    let mut used = MachineStateSet::empty();
    let mut clobbered = MachineStateSet::empty();
    for operation in operations {
        match operation {
            Operation::MapLinuxStack { .. } => {
                add_state(&mut used, S::StackPointer);
                add_states(&mut clobbered, [S::StackPointer, S::Flags]);
                if architecture == Architecture::X86_64 {
                    reads.extend([R::X86Rsp, R::X86Rdi, R::X86Rsi]);
                    writes.extend([
                        R::X86Rsp,
                        R::X86Rax,
                        R::X86Rcx,
                        R::X86Rdx,
                        R::X86Rdi,
                        R::X86Rsi,
                        R::X86R8,
                        R::X86R9,
                        R::X86R10,
                        R::X86R11,
                    ]);
                } else {
                    reads.extend([R::Aarch64X(0), R::Aarch64X(1)]);
                    writes.extend((0..=5).chain([8, 9]).map(R::Aarch64X));
                }
            }
            Operation::X86Reference { operation, .. } => match operation {
                X86Reference::StoreRsp => {
                    reads.push(R::X86Rsp);
                    add_state(&mut used, S::StackPointer);
                }
                X86Reference::StoreRax => reads.push(R::X86Rax),
                X86Reference::LoadRsp | X86Reference::Address(R::X86Rsp) => {
                    writes.push(R::X86Rsp);
                    add_state(&mut clobbered, S::StackPointer);
                }
                X86Reference::LoadRcx => writes.push(R::X86Rcx),
                X86Reference::Address(register) => writes.push(*register),
            },
            Operation::X86Stack { .. } => {
                reads.push(R::X86Rsp);
                writes.push(R::X86Rsp);
                add_state(&mut used, S::StackPointer);
                add_states(&mut clobbered, [S::StackPointer, S::Flags]);
            }
            Operation::X86StackConstant { .. } => {
                reads.push(R::X86Rsp);
                add_state(&mut used, S::StackPointer);
            }
            Operation::X86WriteLength { windows, .. } => {
                writes.push(if *windows { R::X86R8 } else { R::X86Rdx })
            }
            Operation::X86CompareLength { windows, .. } => {
                add_state(&mut clobbered, S::Flags);
                if *windows {
                    reads.push(R::X86Rsp);
                    add_state(&mut used, S::StackPointer);
                } else {
                    reads.extend([R::X86Rax, R::X86Rdi, R::X86Rsi, R::X86Rdx]);
                    writes.extend([R::X86Rax, R::X86Rcx, R::X86R11]);
                }
            }
            Operation::Failure(_) => add_state(&mut used, S::Flags),
            Operation::X86Initialize { .. } | Operation::FailureLabel => {}
            Operation::A64Address { register, .. } => {
                reads.push(R::Aarch64X(*register));
                writes.push(R::Aarch64X(*register));
            }
            Operation::A64Initialize { .. } => {
                reads.extend([R::Aarch64X(9), R::Aarch64X(10)]);
                writes.extend([R::Aarch64X(9), R::Aarch64X(10)]);
            }
            Operation::A64Count { register, .. } => {
                reads.push(R::Aarch64X(*register));
                writes.push(R::Aarch64X(*register));
            }
            Operation::Call(_) => match architecture {
                Architecture::X86_64 => {
                    reads.push(R::X86Rsp);
                    writes.push(R::X86Rsp);
                    add_state(&mut used, S::StackPointer);
                    add_state(&mut clobbered, S::StackPointer);
                }
                Architecture::Aarch64 => writes.push(R::Aarch64X(30)),
                Architecture::Alpha
                | Architecture::Riscv64
                | Architecture::Wasm32
                | Architecture::Wasm64 => {}
            },
            Operation::X86Fixed(template) => x86_template_effects(
                *template,
                &mut reads,
                &mut writes,
                &mut used,
                &mut clobbered,
            ),
            Operation::A64Fixed(template) => a64_template_effects(
                *template,
                &mut reads,
                &mut writes,
                &mut used,
                &mut clobbered,
            ),
        }
    }
    StateEffectsEvidence::new(
        RegisterSet::new(reads),
        RegisterSet::new(writes),
        used,
        clobbered,
    )
}

// @Volatile: Must stay in sync with the x86-64 instruction templates lowered from `X86Template` in `physical_recipes::hosted_entry`.
fn x86_template_effects(
    template: X86Template,
    reads: &mut Vec<R>,
    writes: &mut Vec<R>,
    used: &mut MachineStateSet,
    clobbered: &mut MachineStateSet,
) {
    use X86Template::*;
    match template {
        LinuxArgumentViews => {
            reads.extend([
                R::X86Rsp,
                R::X86Rax,
                R::X86Rdi,
                R::X86Rsi,
                R::X86Rdx,
                R::X86R10,
                R::X86R8,
                R::X86R9,
                R::X86Rcx,
            ]);
            writes.extend([
                R::X86Rsp,
                R::X86Rax,
                R::X86Rdi,
                R::X86Rsi,
                R::X86Rdx,
                R::X86R10,
                R::X86R8,
                R::X86R9,
                R::X86Rcx,
                R::X86R11,
            ]);
            add_states(used, [S::StackPointer, S::Flags]);
            add_states(clobbered, [S::StackPointer, S::Flags]);
        }
        AlignStack | ObserverFrame | ObserverStack => {
            reads.push(R::X86Rsp);
            writes.push(R::X86Rsp);
            add_state(used, S::StackPointer);
            add_states(clobbered, [S::StackPointer, S::Flags]);
        }
        EnvironmentArgument => {
            reads.push(R::X86Rsp);
            writes.extend([R::X86Rcx, R::X86Rdx, R::X86R8]);
            add_state(used, S::StackPointer);
        }
        OpenFileArguments => {
            reads.extend([R::X86Rsp, R::X86R8, R::X86R9]);
            writes.extend([R::X86Rcx, R::X86Rdx, R::X86R8, R::X86R9]);
            add_state(used, S::StackPointer);
            add_state(clobbered, S::Flags);
        }
        FifthPointer => {
            reads.extend([R::X86Rsp, R::X86Rax]);
            add_state(used, S::StackPointer);
        }
        TestEax | CheckEnvironmentExtent | CheckFileHandle => {
            reads.push(R::X86Rax);
            add_state(clobbered, S::Flags);
        }
        WriteArguments => {
            reads.push(R::X86Rsp);
            writes.push(R::X86R9);
            add_state(used, S::StackPointer);
        }
        WindowsExitStatusZero => {
            writes.push(R::X86Rcx);
            add_state(clobbered, S::Flags);
        }
        ReturnZero => {
            reads.extend([R::X86Rax, R::X86Rsp]);
            writes.extend([R::X86Rax, R::X86Rsp]);
            add_state(used, S::StackPointer);
            add_states(clobbered, [S::StackPointer, S::Flags]);
        }
        Return => {
            reads.push(R::X86Rsp);
            writes.push(R::X86Rsp);
            add_state(used, S::StackPointer);
            add_state(clobbered, S::StackPointer);
        }
        LinuxExitZero | LinuxUnitExitZero | LinuxWriteCheck => {
            reads.extend([R::X86Rdi, R::X86Rax]);
            writes.extend([R::X86Rdi, R::X86Rax, R::X86Rcx, R::X86R11]);
            add_state(clobbered, S::Flags);
            if matches!(template, LinuxWriteCheck) {
                add_state(used, S::Flags);
            }
        }
        LinuxWriteStart => writes.extend([R::X86Rax, R::X86Rdi]),
        ObserverSuccess => {
            reads.push(R::X86Rax);
            writes.push(R::X86Rax);
            add_state(clobbered, S::Flags);
        }
        ObserverFailure => writes.push(R::X86Rax),
    }
}
// @Volatile: Must stay in sync with the AArch64 instruction templates lowered from `A64Template` in `physical_recipes::hosted_entry`.
fn a64_template_effects(
    template: A64Template,
    reads: &mut Vec<R>,
    writes: &mut Vec<R>,
    used: &mut MachineStateSet,
    clobbered: &mut MachineStateSet,
) {
    use A64Template::*;
    let general_register = R::Aarch64X;
    match template {
        SaveStackLink => {
            reads.extend([
                general_register(9),
                general_register(10),
                general_register(30),
            ]);
            writes.push(general_register(10));
            add_state(used, S::StackPointer);
        }
        SwitchStack => {
            reads.push(general_register(10));
            add_state(clobbered, S::StackPointer);
        }
        LoadFd => writes.push(general_register(0)),
        DarwinWrite | LinuxWrite => {
            let selector = if matches!(template, DarwinWrite) {
                16
            } else {
                8
            };
            reads.extend([
                general_register(0),
                general_register(1),
                general_register(2),
                general_register(selector),
            ]);
            writes.extend([general_register(0), general_register(selector)]);
            if selector == 16 {
                add_state(clobbered, S::Flags);
                add_state(used, S::Flags);
            }
        }
        CheckWrite => {
            reads.extend([general_register(0), general_register(9)]);
            add_state(used, S::Flags);
            add_state(clobbered, S::Flags);
        }
        DarwinFailure | LinuxFailure | LinuxExitZero => {
            let selector = if matches!(template, DarwinFailure) {
                16
            } else {
                8
            };
            reads.extend([general_register(0), general_register(selector)]);
            writes.extend([general_register(0), general_register(selector)]);
            if selector == 16 {
                add_state(clobbered, S::Flags);
            }
        }
        DarwinComplete | LinuxComplete => {
            reads.extend([
                general_register(9),
                general_register(10),
                general_register(30),
            ]);
            writes.extend([
                general_register(0),
                general_register(10),
                general_register(30),
            ]);
            add_state(clobbered, S::StackPointer);
            if matches!(template, LinuxComplete) {
                reads.extend([general_register(0), general_register(8)]);
                writes.push(general_register(8));
            }
        }
        LinuxArgumentViews => {
            reads.extend((0..=8).map(general_register));
            writes.extend((0..=8).map(general_register));
            add_states(used, [S::StackPointer, S::Flags]);
            add_states(clobbered, [S::StackPointer, S::Flags]);
        }
        SaveLoaderFrame => {
            reads.extend([general_register(29), general_register(30)]);
            writes.push(general_register(29));
            add_state(used, S::StackPointer);
            add_state(clobbered, S::StackPointer);
        }
        RestoreLoaderFrame => {
            writes.extend([general_register(29), general_register(30)]);
            add_state(used, S::StackPointer);
            add_state(clobbered, S::StackPointer);
        }
        WindowsExitStatusZero => writes.push(R::Aarch64X(0)),
        ReturnZero => {
            writes.push(general_register(0));
            reads.push(general_register(30));
        }
        WindowsSaveLoaderStack => {
            reads.extend([general_register(9), general_register(10)]);
            writes.push(general_register(10));
            add_state(used, S::StackPointer);
            add_state(clobbered, S::StackPointer);
        }
        WindowsEnvironmentArguments => {
            reads.push(general_register(10));
            writes.extend([
                general_register(0),
                general_register(1),
                general_register(2),
                general_register(10),
            ]);
            add_state(used, S::StackPointer);
        }
        WindowsCheckBool | WindowsCheckEnvironmentExtent | WindowsCheckFileHandle => {
            reads.push(general_register(0));
            add_state(clobbered, S::Flags);
        }
        WindowsOpenFileArguments => {
            writes.extend([
                general_register(0),
                general_register(1),
                general_register(2),
                general_register(3),
                general_register(4),
                general_register(5),
                general_register(6),
            ]);
            add_state(used, S::StackPointer);
        }
        WindowsStoreHandle => {
            reads.extend([general_register(0), general_register(9)]);
        }
        WindowsRestoreObserverStack => {
            reads.extend([general_register(9), general_register(10)]);
            writes.push(general_register(10));
            add_state(clobbered, S::StackPointer);
        }
        WindowsLoadHandle => {
            reads.push(general_register(9));
            writes.push(general_register(0));
        }
        WindowsWriteArguments => {
            writes.extend([general_register(3), general_register(4)]);
            add_state(used, S::StackPointer);
        }
        WindowsCheckWritten => {
            reads.extend([general_register(9), general_register(10)]);
            writes.push(general_register(9));
            add_state(used, S::StackPointer);
            add_state(clobbered, S::Flags);
        }
        WindowsObserverSuccess | WindowsObserverFailure => {
            writes.push(general_register(0));
        }
        WindowsRestoreAndReturn => {
            reads.extend([
                general_register(9),
                general_register(10),
                general_register(30),
            ]);
            writes.extend([
                general_register(10),
                general_register(29),
                general_register(30),
            ]);
            add_state(used, S::StackPointer);
            add_state(clobbered, S::StackPointer);
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod runtime_order_tests {
    use super::*;

    fn slot(runtime_position: u32) -> ReceiverStorage {
        ReceiverStorage {
            contents: Vec::new(),
            observation_header: Vec::new(),
            runtime_position,
        }
    }

    #[test]
    fn runtime_order_permutes_and_rejects_invalid_telescopes() {
        let storage = [slot(2), slot(0), slot(1)];
        let order = runtime_order(&storage, 6).expect("valid permutation");
        assert_eq!(order.as_slice(), &[1, 2, 0]);
        assert!(runtime_order(&[slot(0), slot(0)], 6).is_err());
        assert!(runtime_order(&[slot(0), slot(2)], 6).is_err());
        assert!(runtime_order(&storage, 2).is_err());
    }
}
