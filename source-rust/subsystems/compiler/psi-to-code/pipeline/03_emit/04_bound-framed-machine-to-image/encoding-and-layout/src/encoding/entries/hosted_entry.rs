// We encode hosted program entry shims for x86-64 and AArch64, emitting
// symbolic fixups for external references and patching local failure branches
// to the single `FailureLabel`.
use super::adapters::NativeAdapterArch;
use calling_conventions::MachineRegister as R;
use machine_code::hosted_entry::{
    EncodedHostedEntry, EntryFixup, EntryFixupKind, EntrySymbol,
    HOSTED_OBSERVATION_FAILURE_EXIT_CODE, WINDOWS_OBSERVATION_GENERIC_WRITE,
    WINDOWS_OBSERVATION_OPEN_EXISTING, WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES,
    WINDOWS_OBSERVATION_PIPE_ENV,
};
use physical_recipes::hosted_entry::{
    A64Template, FailureCondition, HostedEntryProgram, Operation, X86Reference, X86Template,
};

pub fn encode_hosted_entry<Origin>(
    plan: HostedEntryProgram<Origin>,
) -> Result<EncodedHostedEntry, &'static str> {
    let call_overhead = plan.call_overhead();
    let (contract, operations) = plan.into_parts();
    let architecture = NativeAdapterArch::from_architecture(contract.target.architecture)
        .map_err(|_| "hosted entry requires x86-64 or AArch64")?;
    let mut bytes = Vec::with_capacity(operations.len() * 8);
    let mut fixups = Vec::new();
    let mut inline_failures = [0usize; 8];
    let mut inline_failure_count = 0usize;
    let mut overflow_failures = Vec::new();
    let mut failed = None;
    for operation in operations {
        match operation {
            Operation::MapLinuxStack { mapping_bytes } => {
                linux_stack::encode(contract.target, mapping_bytes, &mut bytes)?;
            }
            Operation::X86Fixed(template) => encode_x86_template(template, &mut bytes),
            Operation::X86Reference {
                operation,
                destination,
                addend,
            } => {
                let opcode = match operation {
                    X86Reference::StoreRsp => [0x48, 0x89, 0x25],
                    X86Reference::StoreRax => [0x48, 0x89, 0x05],
                    X86Reference::LoadRsp => [0x48, 0x8b, 0x25],
                    X86Reference::LoadRcx => [0x48, 0x8b, 0x0d],
                    X86Reference::Address(register) => {
                        let code = match register {
                            R::X86Rax => 0,
                            R::X86Rcx => 1,
                            R::X86Rdx => 2,
                            R::X86Rsp => 4,
                            R::X86Rsi => 6,
                            R::X86Rdi => 7,
                            R::X86R8 => 8,
                            R::X86R9 => 9,
                            R::X86Rbx
                            | R::X86Rbp
                            | R::X86R10
                            | R::X86R11
                            | R::X86R12
                            | R::X86R13
                            | R::X86R14
                            | R::X86R15
                            | R::X86Xmm(_)
                            | R::Aarch64X(_)
                            | R::Aarch64V(_)
                            | R::Alpha(_)
                            | R::RiscvX(_)
                            | R::RiscvF(_) => {
                                return Err("hosted pointer register is not encodable");
                            }
                        };
                        [0x48 | ((code >> 3) << 2), 0x8d, 0x05 | ((code & 7) << 3)]
                    }
                };
                bytes.extend(opcode);
                x86_reference(&mut bytes, &mut fixups, destination, addend);
            }
            Operation::X86Initialize {
                destination,
                contents,
            } => {
                bytes.reserve(contents.len() * 7);
                fixups.reserve(contents.len());
                for (offset, byte) in contents.into_iter().enumerate() {
                    // `mov byte ptr [rip + disp32], imm8` puts the 1-byte immediate
                    // after `disp32`, so RIP is 1 byte past the relocation field;
                    // subtracting 1 from the addend compensates for that extra byte.
                    bytes.extend([0xc6, 0x05]);
                    x86_reference(&mut bytes, &mut fixups, destination, offset as i64 - 1);
                    bytes.push(byte);
                }
            }
            Operation::X86Stack {
                bytes: count,
                release,
            } => bytes.extend([0x48, 0x83, if release { 0xc4 } else { 0xec }, count]),
            Operation::X86StackConstant { offset, value } => {
                bytes.extend([0x48, 0xc7, 0x44, 0x24, offset]);
                bytes.extend(value.to_le_bytes());
            }
            Operation::X86WriteLength {
                bytes: count,
                windows,
            } => {
                if windows {
                    bytes.extend([0x41, 0xb8]);
                } else {
                    bytes.push(0xba);
                }
                bytes.extend(count.to_le_bytes());
            }
            Operation::X86CompareLength {
                bytes: count,
                windows,
            } => {
                if windows {
                    bytes.extend([0x81, 0x7c, 0x24, 48]);
                } else {
                    bytes.extend([0x0f, 0x05, 0x48, 0x3d]);
                }
                bytes.extend(count.to_le_bytes());
            }
            Operation::Failure(condition) => {
                if architecture == NativeAdapterArch::X86_64 {
                    bytes.extend([
                        0x0f,
                        match condition {
                            FailureCondition::Zero => 0x84,
                            FailureCondition::NotEqual => 0x85,
                            FailureCondition::AboveOrEqual => 0x83,
                        },
                    ]);
                    let offset = bytes.len();
                    if inline_failure_count < inline_failures.len() {
                        inline_failures[inline_failure_count] = offset;
                        inline_failure_count += 1;
                    } else {
                        overflow_failures.push(offset);
                    }
                    bytes.extend([0; 4]);
                } else {
                    // Skip the unconditional branch when the failure condition
                    // is false so the 26-bit branch reaches any shim size.
                    let skip_condition = match condition {
                        FailureCondition::Zero => 0x1,         // b.ne +8
                        FailureCondition::NotEqual => 0x0,     // b.eq +8
                        FailureCondition::AboveOrEqual => 0x3, // b.lo +8
                    };
                    words(&mut bytes, &[0x5400_0040 | skip_condition]);
                    let offset = bytes.len();
                    if inline_failure_count < inline_failures.len() {
                        inline_failures[inline_failure_count] = offset;
                        inline_failure_count += 1;
                    } else {
                        overflow_failures.push(offset);
                    }
                    words(&mut bytes, &[0x1400_0000]);
                }
            }
            Operation::FailureLabel => {
                if failed.replace(bytes.len()).is_some() {
                    return Err("hosted failure label is duplicated");
                }
            }
            Operation::A64Fixed(template) => encode_a64_template(template, &mut bytes),
            Operation::A64Address {
                register,
                destination,
            } => a64_address(&mut bytes, &mut fixups, register, destination),
            Operation::A64Initialize {
                destination,
                contents,
            } => {
                bytes.reserve(8 + contents.len() * 12);
                a64_address(&mut bytes, &mut fixups, 9, destination);
                for byte in contents {
                    words(
                        &mut bytes,
                        &[
                            0x5280_000a | (u32::from(byte) << 5),
                            0x3900_012a,
                            0x9100_0529,
                        ],
                    );
                }
            }
            Operation::A64Count { register, value } => words(
                &mut bytes,
                &[
                    0xd280_0000 | ((value & 0xffff) << 5) | u32::from(register),
                    0xf2a0_0000 | ((value >> 16) << 5) | u32::from(register),
                ],
            ),
            Operation::Call(destination) => {
                if architecture == NativeAdapterArch::X86_64 {
                    bytes.push(0xe8);
                    x86_reference(&mut bytes, &mut fixups, destination, 0);
                } else {
                    fixups.push(EntryFixup {
                        offset: bytes.len(),
                        destination,
                        addend: 0,
                        kind: EntryFixupKind::Aarch64Branch26,
                    });
                    words(&mut bytes, &[0x9400_0000]);
                }
            }
        }
    }
    if inline_failure_count > 0 {
        let target = failed.ok_or("hosted failure branch lost its target")?;
        for &offset in inline_failures[..inline_failure_count]
            .iter()
            .chain(overflow_failures.iter())
        {
            if architecture == NativeAdapterArch::X86_64 {
                let delta = i32::try_from(target as i128 - offset as i128 - 4)
                    .map_err(|_| "hosted failure branch exceeds rel32")?;
                bytes[offset..offset + 4].copy_from_slice(&delta.to_le_bytes());
            } else {
                let delta = target as i128 - offset as i128;
                if delta % 4 != 0 || !(-134_217_728..134_217_728).contains(&delta) {
                    return Err("hosted failure branch exceeds AArch64 imm26");
                }
                let branch = 0x1400_0000 | ((delta / 4) as u32 & 0x03ff_ffff);
                bytes[offset..offset + 4].copy_from_slice(&branch.to_le_bytes());
            }
        }
    }
    Ok(EncodedHostedEntry {
        target: contract.target,
        mode: contract.mode,
        bytes,
        fixups,
        imports: contract.imports,
        effects: contract.effects,
        call_overhead,
    })
}

fn x86_reference(
    bytes: &mut Vec<u8>,
    fixups: &mut Vec<EntryFixup>,
    destination: EntrySymbol,
    addend: i64,
) {
    fixups.push(EntryFixup {
        offset: bytes.len(),
        destination,
        addend,
        kind: EntryFixupKind::X86Relative32,
    });
    bytes.extend([0; 4]);
}
fn words(bytes: &mut Vec<u8>, values: &[u32]) {
    bytes.reserve(values.len() * 4);
    for &word in values {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
}
fn a64_address(
    bytes: &mut Vec<u8>,
    fixups: &mut Vec<EntryFixup>,
    register: u8,
    destination: EntrySymbol,
) {
    let register = u32::from(register);
    fixups.push(EntryFixup {
        offset: bytes.len(),
        destination,
        addend: 0,
        kind: EntryFixupKind::Aarch64Page21,
    });
    fixups.push(EntryFixup {
        offset: bytes.len() + 4,
        destination,
        addend: 0,
        kind: EntryFixupKind::Aarch64PageOffset12,
    });
    words(
        bytes,
        &[
            0x9000_0000 | register,
            0x9100_0000 | (register << 5) | register,
        ],
    );
}
fn encode_x86_template(template: X86Template, bytes: &mut Vec<u8>) {
    use X86Template::*;
    let encoded: &[u8] = match template {
        LinuxArgumentViews => linux_argument_views::X86_64,
        AlignStack => &[0x48, 0x83, 0xe4, 0xf0],
        ObserverFrame => &[0x48, 0x81, 0xec, 0, 1, 0, 0],
        EnvironmentArgument => {
            for (index, byte) in WINDOWS_OBSERVATION_PIPE_ENV.iter().enumerate() {
                bytes.extend([0xc6, 0x44, 0x24, 64 + index as u8, *byte]);
            }
            &[
                0x48,
                0x8d,
                0x4c,
                0x24,
                64,
                0x48,
                0x8d,
                0x54,
                0x24,
                96,
                0x41,
                0xb8,
                WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES as u8,
                0,
                0,
                0,
            ]
        }
        OpenFileArguments => &[
            0x48, 0x8d, 0x4c, 0x24, 96, 0xba, 0, 0, 0, 0x40, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9,
        ],
        FifthPointer => &[0x48, 0x89, 0x44, 0x24, 32],
        ObserverStack => &[0x48, 0x83, 0xe4, 0xf0, 0x48, 0x83, 0xec, 64],
        TestEax => &[0x85, 0xc0],
        CheckEnvironmentExtent => &[0x3d, 128, 0, 0, 0],
        CheckFileHandle => &[0x48, 0x83, 0xf8, 0xff],
        WriteArguments => &[
            0x4c, 0x8d, 0x4c, 0x24, 48, 0x48, 0xc7, 0x44, 0x24, 32, 0, 0, 0, 0,
        ],
        WindowsExitStatusZero => &[0x31, 0xc9], // xor ecx, ecx
        ReturnZero => &[0x31, 0xc0, 0xc3],
        Return => &[0xc3],
        LinuxExitZero | LinuxUnitExitZero => {
            &[0x31, 0xff, 0xb8, 0xe7, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]
        }
        LinuxWriteStart => &[0xb8, 1, 0, 0, 0, 0xbf, 3, 0, 0, 0],
        LinuxWriteCheck => &[
            0x74, 14, 0xbf, 200, 0, 0, 0, 0xb8, 0xe7, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
        ],
        ObserverSuccess => &[0x31, 0xc0, 0xeb, 5],
        ObserverFailure => &[0xb8, 200, 0, 0, 0],
    };
    bytes.extend_from_slice(encoded);
}
fn encode_a64_template(template: A64Template, bytes: &mut Vec<u8>) {
    use A64Template::*;
    let encoded: &[u32] = match template {
        LinuxArgumentViews => linux_argument_views::AARCH64,
        SaveStackLink => &[0x9100_03ea, 0xa900_792a],
        SwitchStack => &[0x9100_015f],
        LoadFd => &[0xd280_0060],
        DarwinWrite => &[0xd280_0090, 0xd400_1001, 0x5400_00a2],
        LinuxWrite => &[0xd280_0808, 0xd400_0001],
        CheckWrite => &[0xeb09_001f, 0x5400_00a0],
        DarwinFailure => &[0xd280_1900, 0xd280_0030, 0xd400_1001, 0xd420_0000],
        LinuxFailure => &[0xd280_1900, 0xd280_0bc8, 0xd400_0001, 0xd420_0000],
        DarwinComplete => &[0xa940_792a, 0x9100_015f, 0x5280_0000, 0xd65f_03c0],
        LinuxComplete => &[
            0xa940_792a,
            0x9100_015f,
            0x5280_0000,
            0xd280_0bc8,
            0xd400_0001,
            0xd420_0000,
        ],
        SaveLoaderFrame => &[0xa9bf_7bfd, 0x9100_03fd],
        RestoreLoaderFrame => &[0xa8c1_7bfd],
        WindowsExitStatusZero => &[0x5280_0000], // mov w0, #0
        ReturnZero => &[0x5280_0000, 0xd65f_03c0],
        LinuxExitZero => &[0xd280_0000, 0xd280_0bc8, 0xd400_0001, 0xd420_0000],
        WindowsSaveLoaderStack => &[0x9100_03ea, 0xf900_012a, 0xd104_03ff],
        WindowsEnvironmentArguments => {
            for (index, byte) in WINDOWS_OBSERVATION_PIPE_ENV.iter().enumerate() {
                words(
                    bytes,
                    &[
                        0x5280_000a | (u32::from(*byte) << 5),
                        0x3900_03ea | (((64 + index) as u32) << 10),
                    ],
                );
            }
            &[
                0x9101_03e0,
                0x9101_83e1,
                0x5280_0002 | (WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES << 5),
            ]
        }
        WindowsCheckBool => &[0x7100_001f],
        WindowsCheckEnvironmentExtent => {
            &[0x7100_001f | (WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES << 10)]
        }
        WindowsOpenFileArguments => &[
            0x9101_83e0,
            0x52a0_0001 | ((WINDOWS_OBSERVATION_GENERIC_WRITE >> 16) << 5),
            0x5280_0002,
            0xd280_0003,
            0x5280_0004 | (WINDOWS_OBSERVATION_OPEN_EXISTING << 5),
            0x5280_0005,
            0xd280_0006,
        ],
        WindowsCheckFileHandle => &[0xb100_041f],
        WindowsStoreHandle => &[0xf900_0520],
        WindowsRestoreObserverStack => &[0xf940_012a, 0xd101_015f],
        WindowsLoadHandle => &[0xf940_0520],
        WindowsWriteArguments => &[0x9100_c3e3, 0xd280_0004],
        WindowsCheckWritten => &[0xb940_33e9, 0x6b0a_013f],
        WindowsObserverSuccess => &[0x5280_0000, 0x1400_0002],
        WindowsObserverFailure => &[0x5280_0000 | (HOSTED_OBSERVATION_FAILURE_EXIT_CODE << 5)],
        WindowsRestoreAndReturn => &[0xf940_012a, 0x9100_015f, 0xa8c1_7bfd, 0xd65f_03c0],
    };
    words(bytes, encoded);
}

#[path = "linux_argument_views.rs"]
mod linux_argument_views;
#[path = "linux_stack.rs"]
mod linux_stack;
