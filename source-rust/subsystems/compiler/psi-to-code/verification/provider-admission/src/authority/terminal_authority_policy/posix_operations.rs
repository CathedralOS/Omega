// Support module classifying reviewed Linux syscalls and libSystem/glibc
// imports by physical operation identity rather than authored method names.

use runtime_abi::{DescriptorOperation, descriptor_system_call};
use semantic_vocabulary::{TerminalAuthorityClass as Class, TerminalAuthorityDisposition};
use std::sync::OnceLock;
use target::{LinuxFilesystemOperation as Op, TargetProfile};
use terminal_authority_receipts::{
    NormalizedForeignArgumentContract, NormalizedForeignTerminalMechanismIdentity,
    SyscallTerminalMechanismIdentity, TerminalMechanismIdentity,
};

use super::TerminalAuthorityPolicyRow;

const METADATA: &[Class] = &[Class::FilesystemMetadataQuery];
const SET_METADATA: &[Class] = &[Class::FilesystemMetadataMutation];
const NAMESPACE: &[Class] = &[Class::FilesystemNamespaceMutation];
const DIRECTORY: &[Class] = &[Class::DirectoryEnumeration];
const CREATE_DIRECTORY: &[Class] = &[
    Class::FilesystemNamespaceMutation,
    Class::FilesystemMetadataMutation,
];
const SET_LENGTH: &[Class] = &[Class::FilesystemContentWrite];
const FILESYSTEM_ALL: &[Class] = &[
    Class::FilesystemContentRead,
    Class::FilesystemContentWrite,
    Class::FilesystemMetadataQuery,
    Class::DirectoryEnumeration,
    Class::FilesystemNamespaceMutation,
    Class::FilesystemMetadataMutation,
];

fn linux_operation(target: TargetProfile, number: u32) -> Option<&'static [Class]> {
    if matches!(
        (target, number),
        (TargetProfile::LinuxX64, 60 | 231)
            | (
                TargetProfile::LinuxArm64 | TargetProfile::LinuxRiscv64,
                93 | 94
            )
    ) {
        return Some(&[Class::ProcessTermination]);
    }
    // SYS_futex (202 on x86-64, 98 on arm64) operates on caller-owned words.
    if matches!(
        (target, number),
        (TargetProfile::LinuxX64, 202) | (TargetProfile::LinuxArm64, 98)
    ) {
        return Some(&[]);
    }
    linux_filesystem_classes(Op::from_syscall(target, i64::from(number))?)
}

fn linux_filesystem_classes(operation: Op) -> Option<&'static [Class]> {
    Some(match operation {
        Op::Fstat | Op::Newfstatat | Op::Readlinkat => METADATA,
        Op::Fchmod | Op::Fchmodat | Op::Fchown | Op::Fchownat | Op::Utimensat => SET_METADATA,
        Op::Linkat | Op::Renameat | Op::Symlinkat | Op::Unlinkat => NAMESPACE,
        Op::Getdents64 => DIRECTORY,
        Op::Mkdirat => CREATE_DIRECTORY,
        Op::Ftruncate => SET_LENGTH,
        Op::Dup | Op::Fsync | Op::Fdatasync | Op::Lseek | Op::Flock => &[],
        Op::Openat => FILESYSTEM_ALL,
        // Arbitrary descriptor read/write/close cannot receive a host-independent
        // filesystem-only classification because the descriptor may refer to a
        // socket, pipe, or terminal; they require private-namespace or checked
        // lifecycle evidence instead.
        Op::Close | Op::Pread64 | Op::Pwrite64 => return None,
    })
}

/// An arbitrary descriptor has no host-independent filesystem classification.
/// Inside the private namespace its only possible objects are this invocation's
/// files, directories and captured pipes. Reuse the target's adapter table.
pub(crate) fn private_linux_syscall_classes(
    call: SyscallTerminalMechanismIdentity,
) -> Option<&'static [Class]> {
    if call.checked_argument_contract().is_zero() {
        return None;
    }
    let target = call.target();
    let number = i64::from(call.number());
    if let Some((_, operation)) = descriptor_system_call(target, number) {
        Some(match operation {
            DescriptorOperation::Read => &[Class::FilesystemContentRead, Class::ProcessInput],
            DescriptorOperation::Write => &[Class::FilesystemContentWrite, Class::ProcessOutput],
        })
    } else {
        Some(match Op::from_syscall(target, number)? {
            Op::Openat => &[
                Class::FilesystemContentRead,
                Class::FilesystemContentWrite,
                Class::FilesystemNamespaceMutation,
                Class::FilesystemMetadataMutation,
            ],
            Op::Close => &[],
            Op::Pread64 => &[Class::FilesystemContentRead],
            Op::Pwrite64 => &[Class::FilesystemContentWrite],
            // These have host-independent classifications in the ordinary policy.
            other @ (Op::Dup
            | Op::Lseek
            | Op::Mkdirat
            | Op::Unlinkat
            | Op::Newfstatat
            | Op::Fstat
            | Op::Getdents64
            | Op::Readlinkat
            | Op::Fchmodat
            | Op::Fchmod
            | Op::Renameat
            | Op::Linkat
            | Op::Symlinkat
            | Op::Ftruncate
            | Op::Utimensat
            | Op::Fsync
            | Op::Fdatasync
            | Op::Flock
            | Op::Fchownat
            | Op::Fchown) => linux_filesystem_classes(other)?,
        })
    }
}

#[cfg(test)]
fn private_linux_syscall_authority(
    call: SyscallTerminalMechanismIdentity,
) -> Option<TerminalAuthorityDisposition> {
    private_linux_syscall_classes(call)
        .map(|classes| TerminalAuthorityDisposition::from_classes(classes.iter().copied()))
}

struct PosixImport {
    locator: target::ForeignLocatorIdentityDigest, // Normalized Mach-O or ELF versioned locator digest; table is sorted by these bytes.
    classes: &'static [Class], // Physical authority classes exercised by this exact export.
}

fn reviewed_import(
    foreign: NormalizedForeignTerminalMechanismIdentity,
) -> Option<&'static [Class]> {
    use TargetProfile::{LinuxArm64, LinuxX64, MacosArm64, MacosX64};
    if !matches!(
        foreign.target(),
        LinuxArm64 | LinuxX64 | MacosArm64 | MacosX64
    ) || foreign.implementation_contract().is_zero()
        || foreign.argument_contract() != NormalizedForeignArgumentContract::AdmittedPlan
    {
        return None;
    }
    static IMPORTS: OnceLock<Vec<PosixImport>> = OnceLock::new();
    let imports = IMPORTS.get_or_init(|| {
        let operations: &[(&[u8], &[Class])] = &[
            (b"___error", &[]),
            (b"_dup", &[]),
            (b"_lseek", &[]),
            (b"_fsync", &[]),
            (b"_fdatasync", &[]),
            (b"_flock", &[]),
            (b"_fstat", METADATA),
            (b"_fstatat", METADATA),
            (b"_readlink", METADATA),
            (b"_realpath", METADATA),
            (b"_chmod", SET_METADATA),
            (b"_fchmod", SET_METADATA),
            (b"_futimens", SET_METADATA),
            (b"_chown", SET_METADATA),
            (b"_lchown", SET_METADATA),
            (b"_fchown", SET_METADATA),
            (b"_unlink", NAMESPACE),
            (b"_unlinkat", NAMESPACE),
            (b"_link", NAMESPACE),
            (b"_rename", NAMESPACE),
            (b"_rmdir", NAMESPACE),
            (b"_symlink", NAMESPACE),
            (b"_mkdir", CREATE_DIRECTORY),
            (b"___getdirentries64", DIRECTORY),
            (b"_ftruncate", SET_LENGTH),
            (b"_open", FILESYSTEM_ALL),
            (b"___open", FILESYSTEM_ALL),
            (b"_openat", FILESYSTEM_ALL),
            (b"__exit", &[Class::ProcessTermination]),
            (b"_pthread_create", &[]),
            (b"_pthread_join", &[]),
            (b"_pthread_set_qos_class_self_np", &[]),
            (b"___ulock_wait", &[]),
            (b"___ulock_wake", &[]),
            (b"_sysconf", &[]),
            (b"_sysctlbyname", &[]),
        ];
        let linux_imports: &[(TargetProfile, &[u8], &[u8], &[Class])] = &[
            (LinuxX64, b"__errno_location", b"GLIBC_2.2.5", &[]),
            (LinuxArm64, b"__errno_location", b"GLIBC_2.17", &[]),
            (LinuxX64, b"realpath", b"GLIBC_2.3", METADATA),
            (LinuxArm64, b"realpath", b"GLIBC_2.17", METADATA),
            (LinuxX64, b"pthread_create", b"GLIBC_2.34", &[]),
            (LinuxArm64, b"pthread_create", b"GLIBC_2.34", &[]),
            (LinuxX64, b"pthread_join", b"GLIBC_2.34", &[]),
            (LinuxArm64, b"pthread_join", b"GLIBC_2.34", &[]),
            (LinuxX64, b"sysconf", b"GLIBC_2.2.5", &[]),
            (LinuxArm64, b"sysconf", b"GLIBC_2.17", &[]),
        ];
        let mut imports = Vec::with_capacity(operations.len() * 2 + linux_imports.len());
        for target in [MacosArm64, MacosX64] {
            for &(symbol, classes) in operations {
                let locator = target::normalize_foreign_locator(
                    target::ForeignLocatorCandidate::MachODylibSymbol {
                        install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                        symbol: symbol.to_vec(),
                    },
                    target,
                )
                .expect("reviewed libSystem import");
                imports.push(PosixImport {
                    locator: locator.identity_digest(),
                    classes,
                });
            }
        }
        for &(target, symbol, version, classes) in linux_imports {
            let locator = target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::ElfVersioned {
                    object: b"libc.so.6".to_vec(),
                    symbol: symbol.to_vec(),
                    version: version.to_vec(),
                },
                target,
            )
            .expect("reviewed glibc filesystem import");
            imports.push(PosixImport {
                locator: locator.identity_digest(),
                classes,
            });
        }
        imports.sort_unstable_by_key(|row| row.locator.as_bytes());
        debug_assert!(
            imports
                .windows(2)
                .all(|pair| pair[0].locator.as_bytes() < pair[1].locator.as_bytes()),
            "reviewed POSIX import table must have unique sorted locators"
        );
        imports
    });
    let index = imports
        .binary_search_by_key(&foreign.locator_identity().as_bytes(), |row| {
            row.locator.as_bytes()
        })
        .ok()?;
    Some(imports[index].classes)
}

pub(crate) fn mechanism_row(
    mechanism: TerminalMechanismIdentity,
) -> Option<TerminalAuthorityPolicyRow> {
    let classes = match mechanism {
        TerminalMechanismIdentity::NormalizedForeign(import) => reviewed_import(import)?,
        TerminalMechanismIdentity::Syscall(call) => {
            if call.checked_argument_contract().is_zero() {
                return None;
            }
            linux_operation(call.target(), call.number())?
        }
        TerminalMechanismIdentity::CompilerIntrinsic(_)
        | TerminalMechanismIdentity::CheckedPhysical(_)
        | TerminalMechanismIdentity::Table { .. } => return None,
    };
    Some(TerminalAuthorityPolicyRow::new(
        mechanism,
        TerminalAuthorityDisposition::from_classes(classes.iter().copied()),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::BoundaryCallingPlanCommitment;
    use terminal_authority_receipts::{
        CheckedSyscallArgumentContractIdentity, SyscallTerminalMechanismIdentity,
    };

    fn darwin(
        library: &[u8],
        symbol: &[u8],
        plan: u8,
    ) -> NormalizedForeignTerminalMechanismIdentity {
        let locator = target::normalize_foreign_locator(
            target::ForeignLocatorCandidate::MachODylibSymbol {
                install_name: library.to_vec(),
                symbol: symbol.to_vec(),
            },
            TargetProfile::MacosArm64,
        )
        .unwrap();
        NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
            &locator,
            BoundaryCallingPlanCommitment::from_digest([plan; 32]),
        )
    }

    #[test]
    fn readlink_uses_the_selected_library_and_preserves_each_admitted_calling_plan() {
        for plan in [1, 2] {
            let readlink = darwin(b"/usr/lib/libSystem.B.dylib", b"_readlink", plan);
            let row = mechanism_row(readlink.into()).unwrap();
            assert_eq!(row.mechanism(), readlink.into());
            assert_eq!(row.disposition().classes(), METADATA);
        }
        let other = darwin(b"/fixture/other.dylib", b"_readlink", 1);
        assert!(mechanism_row(other.into()).is_none());
        for symbol in [b"_read".as_slice(), b"_write", b"_close", b"_other"] {
            let import = darwin(b"/usr/lib/libSystem.B.dylib", symbol, 1);
            assert!(mechanism_row(import.into()).is_none());
        }
    }

    #[test]
    fn linux_error_state_binds_the_libc_object_and_version_for_each_target() {
        for (target, version) in [
            (TargetProfile::LinuxX64, b"GLIBC_2.2.5".as_slice()),
            (TargetProfile::LinuxArm64, b"GLIBC_2.17"),
        ] {
            let errno = |object: &[u8], version: &[u8]| {
                let locator = target::normalize_foreign_locator(
                    target::ForeignLocatorCandidate::ElfVersioned {
                        object: object.to_vec(),
                        symbol: b"__errno_location".to_vec(),
                        version: version.to_vec(),
                    },
                    target,
                )
                .unwrap();
                NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                    &locator,
                    BoundaryCallingPlanCommitment::from_digest([4; 32]),
                )
            };
            let import = errno(b"libc.so.6", version);
            let row = mechanism_row(import.into()).unwrap();
            assert_eq!(row.mechanism(), import.into());
            assert!(row.disposition().classes().is_empty());
            assert!(mechanism_row(errno(b"libother.so", version).into()).is_none());
            assert!(mechanism_row(errno(b"libc.so.6", b"OTHER_1.0").into()).is_none());
        }
    }

    #[test]
    fn joined_native_operations_keep_the_receivers_supplied_policy() {
        let readlink = darwin(b"/usr/lib/libSystem.B.dylib", b"_readlink", 3);
        let fstat = darwin(b"/usr/lib/libSystem.B.dylib", b"_fstat", 3);
        let supplied = TerminalAuthorityDisposition::from_classes([Class::FilesystemContentRead]);
        let receiver = super::super::terminal_authority_policy_with_rows(vec![
            TerminalAuthorityPolicyRow::new(fstat.into(), supplied.clone()),
        ])
        .unwrap();
        let policy = receiver
            .with_reviewed_operations(Vec::new(), [readlink.into(), fstat.into(), readlink.into()])
            .unwrap()
            .unwrap();
        assert_eq!(policy.classify(readlink).unwrap().classes(), METADATA);
        assert_eq!(policy.classify(fstat).unwrap(), supplied);
        assert!(
            policy
                .with_reviewed_operations(Vec::new(), [readlink.into()])
                .unwrap()
                .is_none()
        );
        assert!(receiver.classify(readlink).is_err());
        assert_eq!(
            policy
                .classify(native_intrinsics::CompilerIntrinsicExecutionIdentity::HostedWriteByteI32)
                .unwrap()
                .classes(),
            &[Class::ProcessOutput],
        );
    }

    #[test]
    fn linux_filesystem_calls_require_the_right_target_and_checked_contract() {
        for (target, number) in [
            (TargetProfile::LinuxX64, 267),
            (TargetProfile::LinuxArm64, 78),
        ] {
            let checked = CheckedSyscallArgumentContractIdentity::from_digest([7; 32]);
            let readlink = SyscallTerminalMechanismIdentity::new(target, number, checked);
            let row = mechanism_row(readlink.into()).unwrap();
            assert_eq!(row.mechanism(), readlink.into());
            assert_eq!(row.disposition().classes(), METADATA);
            let unchecked = SyscallTerminalMechanismIdentity::new(
                target,
                number,
                CheckedSyscallArgumentContractIdentity::from_digest([0; 32]),
            );
            assert!(mechanism_row(unchecked.into()).is_none());
        }
        let checked = CheckedSyscallArgumentContractIdentity::from_digest([7; 32]);
        // The same number means fchown on x86-64 and exit on arm64 and riscv64.
        for (target, classes) in [
            (TargetProfile::LinuxX64, SET_METADATA),
            (TargetProfile::LinuxArm64, &[Class::ProcessTermination][..]),
            (
                TargetProfile::LinuxRiscv64,
                &[Class::ProcessTermination][..],
            ),
        ] {
            let call = SyscallTerminalMechanismIdentity::new(target, 93, checked);
            assert_eq!(
                mechanism_row(call.into()).unwrap().disposition().classes(),
                classes
            );
        }
        for (target, number) in [
            (TargetProfile::LinuxArm64, 267),
            (TargetProfile::LinuxRiscv64, 231),
            (TargetProfile::LinuxX64, 1),
            (TargetProfile::LinuxArm64, 57),
        ] {
            let call = SyscallTerminalMechanismIdentity::new(target, number, checked);
            assert!(mechanism_row(call.into()).is_none());
        }
    }

    #[test]
    fn thread_and_wait_wake_posix_operations_classify_on_exact_targets() {
        let checked = CheckedSyscallArgumentContractIdentity::from_digest([9; 32]);
        for (target, number) in [
            (TargetProfile::LinuxX64, 202),
            (TargetProfile::LinuxArm64, 98),
        ] {
            let futex = SyscallTerminalMechanismIdentity::new(target, number, checked);
            let row = mechanism_row(futex.into()).unwrap();
            assert!(row.disposition().classes().is_empty());
        }
        // Swapped futex numbers must not classify on the wrong architecture.
        assert!(
            mechanism_row(
                SyscallTerminalMechanismIdentity::new(TargetProfile::LinuxX64, 98, checked).into()
            )
            .is_none()
        );
        assert!(
            mechanism_row(
                SyscallTerminalMechanismIdentity::new(TargetProfile::LinuxArm64, 202, checked)
                    .into()
            )
            .is_none()
        );

        for symbol in [
            b"_pthread_create".as_slice(),
            b"_pthread_join",
            b"_pthread_set_qos_class_self_np",
            b"___ulock_wait",
            b"___ulock_wake",
            b"_sysconf",
            b"_sysctlbyname",
        ] {
            let import = darwin(b"/usr/lib/libSystem.B.dylib", symbol, 2);
            let row = mechanism_row(import.into()).unwrap();
            assert!(row.disposition().classes().is_empty());
        }

        for (target, symbol, version) in [
            (
                TargetProfile::LinuxX64,
                b"pthread_create".as_slice(),
                b"GLIBC_2.34".as_slice(),
            ),
            (TargetProfile::LinuxArm64, b"pthread_create", b"GLIBC_2.34"),
            (TargetProfile::LinuxX64, b"pthread_join", b"GLIBC_2.34"),
            (TargetProfile::LinuxArm64, b"pthread_join", b"GLIBC_2.34"),
            (TargetProfile::LinuxX64, b"sysconf", b"GLIBC_2.2.5"),
            (TargetProfile::LinuxArm64, b"sysconf", b"GLIBC_2.17"),
        ] {
            let locator = target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::ElfVersioned {
                    object: b"libc.so.6".to_vec(),
                    symbol: symbol.to_vec(),
                    version: version.to_vec(),
                },
                target,
            )
            .unwrap();
            let import = NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                &locator,
                BoundaryCallingPlanCommitment::from_digest([5; 32]),
            );
            let row = mechanism_row(import.into()).unwrap();
            assert!(row.disposition().classes().is_empty());
        }
    }

    #[test]
    fn private_linux_syscall_authority_classifies_descriptor_and_private_fs_ops() {
        let checked = CheckedSyscallArgumentContractIdentity::from_digest([3; 32]);
        let unchecked = CheckedSyscallArgumentContractIdentity::from_digest([0; 32]);
        for (target, read_nr, write_nr, openat_nr, close_nr, pread_nr, pwrite_nr, stat_nr) in [
            (TargetProfile::LinuxX64, 0, 1, 257, 3, 17, 18, 262),
            (TargetProfile::LinuxArm64, 63, 64, 56, 57, 67, 68, 79),
        ] {
            assert_eq!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, read_nr, checked,
                ))
                .unwrap(),
                TerminalAuthorityDisposition::from_classes([
                    Class::FilesystemContentRead,
                    Class::ProcessInput,
                ]),
            );
            assert_eq!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, write_nr, checked,
                ))
                .unwrap(),
                TerminalAuthorityDisposition::from_classes([
                    Class::FilesystemContentWrite,
                    Class::ProcessOutput,
                ]),
            );
            assert_eq!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, openat_nr, checked,
                ))
                .unwrap()
                .classes()
                .len(),
                4,
            );
            assert!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, close_nr, checked,
                ))
                .unwrap()
                .classes()
                .is_empty()
            );
            assert_eq!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, pread_nr, checked,
                ))
                .unwrap()
                .classes(),
                &[Class::FilesystemContentRead],
            );
            assert_eq!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, pwrite_nr, checked,
                ))
                .unwrap()
                .classes(),
                &[Class::FilesystemContentWrite],
            );
            assert_eq!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, stat_nr, checked,
                ))
                .unwrap()
                .classes(),
                METADATA,
            );
            assert!(
                private_linux_syscall_authority(SyscallTerminalMechanismIdentity::new(
                    target, read_nr, unchecked,
                ))
                .is_none()
            );
        }
        // LinuxRiscv64 models generic Linux descriptor read/write (63/64) via runtime_abi.
        assert_eq!(
            private_linux_syscall_classes(SyscallTerminalMechanismIdentity::new(
                TargetProfile::LinuxRiscv64,
                63,
                checked,
            )),
            Some(&[Class::FilesystemContentRead, Class::ProcessInput][..]),
        );
        assert_eq!(
            private_linux_syscall_classes(SyscallTerminalMechanismIdentity::new(
                TargetProfile::LinuxRiscv64,
                64,
                checked,
            )),
            Some(&[Class::FilesystemContentWrite, Class::ProcessOutput][..]),
        );
        assert!(
            private_linux_syscall_classes(SyscallTerminalMechanismIdentity::new(
                TargetProfile::LinuxRiscv64,
                63,
                unchecked,
            ))
            .is_none()
        );
    }
}
