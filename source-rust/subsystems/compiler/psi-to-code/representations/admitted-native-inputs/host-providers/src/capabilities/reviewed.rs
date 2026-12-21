//! Conservative classes for unconstrained imports with a checked calling plan.
use semantic_vocabulary::TerminalAuthorityClass as Class;
use std::sync::OnceLock;
use target::{ForeignLocatorIdentityDigest, TargetProfile};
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

struct ReviewedImport {
    target: TargetProfile,
    locator: target::ForeignLocatorIdentityDigest, // Target-specific, case-sensitive PE library + export digest; sorted for binary search.
    classes: &'static [Class], // Conservative physical authority classes for unconstrained calls to this export.
}

// Fixed native API meanings, not grants derived from source effects.
// Generic `ReadFile` can consume and echo console input, and `WriteFile` can
// write to a console, so both carry process I/O classes alongside filesystem
// content access. `CreateFileW` and `NtOpenFile` conservatively take all six
// filesystem facets. `DuplicateHandle`, `CloseHandle`, and CRT `_read`/`_write`
// stay unclassified here because they operate on arbitrary handles/descriptors
// (and CRT invalid-parameter handlers can run application callbacks) without
// checked lifecycle or argument evidence.
fn windows_imports() -> &'static [ReviewedImport] {
    static IMPORTS: OnceLock<Vec<ReviewedImport>> = OnceLock::new();
    IMPORTS.get_or_init(|| {
        let imports: &[(&[u8], &[u8], &[Class])] = &[
            (b"kernel32.dll", b"GetLastError", &[]),
            (b"kernel32.dll", b"SetLastError", &[]),
            (b"kernel32.dll", b"GetCurrentProcess", &[]),
            (b"kernel32.dll", b"GetCommandLineA", &[]),
            (b"kernel32.dll", b"lstrcpynA", &[]),
            (b"ntdll.dll", b"RtlNtStatusToDosError", &[]),
            (b"kernel32.dll", b"WideCharToMultiByte", &[]),
            // Preserve the existing Time and Console cohort coverage while
            // closing the Windows path to method-name classification.
            (b"kernel32.dll", b"Sleep", &[]),
            (b"kernel32.dll", b"CreateThread", &[]),
            (b"kernel32.dll", b"WaitForSingleObject", &[]),
            (b"kernel32.dll", b"GetSystemInfo", &[]),
            (b"kernel32.dll", b"GetLogicalProcessorInformation", &[]),
            (b"api-ms-win-core-synch-l1-2-0.dll", b"WaitOnAddress", &[]),
            (
                b"api-ms-win-core-synch-l1-2-0.dll",
                b"WakeByAddressSingle",
                &[],
            ),
            (
                b"api-ms-win-core-synch-l1-2-0.dll",
                b"WakeByAddressAll",
                &[],
            ),
            (
                b"kernel32.dll",
                b"ExitProcess",
                &[Class::ProcessTermination],
            ),
            (b"kernel32.dll", b"CreateFileW", FILESYSTEM_ALL),
            (b"ntdll.dll", b"NtOpenFile", FILESYSTEM_ALL),
            (
                b"kernel32.dll",
                b"ReadFile",
                &[
                    Class::FilesystemContentRead,
                    Class::ProcessInput,
                    Class::ProcessOutput,
                ],
            ),
            (
                b"kernel32.dll",
                b"WriteFile",
                &[Class::FilesystemContentWrite, Class::ProcessOutput],
            ),
            (
                b"ntdll.dll",
                b"NtQueryInformationFile",
                &[Class::FilesystemMetadataQuery],
            ),
            (
                b"kernel32.dll",
                b"GetFinalPathNameByHandleW",
                &[Class::FilesystemMetadataQuery],
            ),
            (
                b"kernel32.dll",
                b"CreateDirectoryW",
                &[
                    Class::FilesystemNamespaceMutation,
                    Class::FilesystemMetadataMutation,
                ],
            ),
            (
                b"kernel32.dll",
                b"DeleteFileW",
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                b"kernel32.dll",
                b"RemoveDirectoryW",
                &[Class::FilesystemNamespaceMutation],
            ),
        ];
        // The same exports mean the same operation on every Windows target;
        // each target's locator is a distinct reviewed key.
        let pe_targets = target::TargetProfile::ALL
            .into_iter()
            .filter(|profile| profile.imports_through_pe());
        let pe_target_count = target::TargetProfile::ALL
            .into_iter()
            .filter(|profile| profile.imports_through_pe())
            .count();
        let mut entries = Vec::with_capacity(imports.len() * pe_target_count);
        for profile in pe_targets {
            for &(library, export, classes) in imports {
                let locator = target::normalize_foreign_locator(
                    target::ForeignLocatorCandidate::PeByName {
                        library: library.to_vec(),
                        export: export.to_vec(),
                    },
                    profile,
                )
                .expect("reviewed Windows API locator");
                entries.push(ReviewedImport {
                    target: profile,
                    locator: locator.identity_digest(),
                    classes,
                });
            }
        }
        entries.sort_unstable_by_key(|entry| entry.locator.as_bytes());
        debug_assert!(
            entries
                .windows(2)
                .all(|pair| pair[0].locator.as_bytes() < pair[1].locator.as_bytes()),
            "reviewed Windows import table must have unique sorted locators"
        );
        entries
    })
}

fn posix_imports() -> &'static [ReviewedImport] {
    use TargetProfile::{LinuxArm64, LinuxX64, MacosArm64, MacosX64};
    static IMPORTS: OnceLock<Vec<ReviewedImport>> = OnceLock::new();
    IMPORTS.get_or_init(|| {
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
                imports.push(ReviewedImport {
                    target,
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
            imports.push(ReviewedImport {
                target,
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
    })
}
pub(super) fn classes(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static [Class]> {
    let rows = if target.imports_through_pe() {
        windows_imports()
    } else {
        posix_imports()
    };
    let index = rows
        .binary_search_by_key(&locator.as_bytes(), |row| row.locator.as_bytes())
        .ok()?;
    let row = &rows[index];
    (row.target == target).then_some(row.classes)
}
