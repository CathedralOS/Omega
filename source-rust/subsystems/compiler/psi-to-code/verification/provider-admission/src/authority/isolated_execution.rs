// Reconciles an admitted entry's physical and foreign authority leaves against
// the bounded resources (`IsolatedExecutionGrant`) provided by an isolated runner.

use crate::AdmittedNativeProviders;
use crate::terminal_authority_policy::private_linux_syscall_classes;
use diagnostics::Diagnostic;
use runtime_abi::{
    DescriptorOperation, descriptor_import_by_digest, descriptor_mode_import_by_digest,
    descriptor_system_call,
};
#[cfg(test)]
use semantic_vocabulary::TerminalAuthorityDisposition;
use semantic_vocabulary::{PortableFilesystemAuthorityFacet, TerminalAuthorityClass as Class};
use std::sync::OnceLock;
use target::{ForeignLocatorCandidate, ForeignLocatorIdentityDigest, TargetProfile};
use terminal_authority_receipts::{
    NormalizedForeignTerminalMechanismIdentity, TerminalAuthorityClosureLeaf,
    TerminalMechanismIdentity,
};

// Packs `TerminalAuthorityClass` tags into a u16 bitmask so grant checks
// reduce to `required & !granted` and `trailing_zeros` indexes `Class::ALL`.
const fn class_mask(classes: &[Class]) -> u16 {
    let mut mask = 0u16;
    let mut index = 0usize;
    while index < classes.len() {
        mask |= 1u16 << classes[index].canonical_tag();
        index += 1;
    }
    mask
}

const fn first_missing_in_mask(granted: u16, required: u16) -> Option<Class> {
    let missing = required & !granted;
    if missing == 0 {
        None
    } else {
        Some(Class::ALL[missing.trailing_zeros() as usize])
    }
}

struct ScopedForeignEntry {
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
    requires_private_fs: bool, // True when the runner must have mapped a private filesystem root before allowing this import.
    mask: u16,                 // Bitmask of `TerminalAuthorityClass` tags required by this import.
}

fn sort_scoped_foreign_entries(entries: &mut [ScopedForeignEntry]) {
    entries.sort_unstable_by_key(|entry| (entry.locator.as_bytes(), entry.target as u8));
}

fn lookup_scoped_foreign_entry(
    entries: &[ScopedForeignEntry],
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
    private_filesystem: bool,
) -> Option<u16> {
    entries
        .binary_search_by_key(&(locator.as_bytes(), target as u8), |entry| {
            (entry.locator.as_bytes(), entry.target as u8)
        })
        .ok()
        .map(|index| &entries[index])
        .filter(|entry| !entry.requires_private_fs || private_filesystem)
        .map(|entry| entry.mask)
}

#[derive(Debug, Clone)]
pub struct IsolatedExecutionGrant {
    classes_mask: u16, // Bitmask of `TerminalAuthorityClass` tags granted by the isolated runner.
    target: TargetProfile, // Exact target profile this grant applies to; foreign/syscall leaves for other targets fail closed.
    private_filesystem: bool, // True when the runner confines filesystem operations beneath a private root.
}

impl IsolatedExecutionGrant {
    /// The runner captures stdout and stderr and contains process termination.
    pub fn captured_process(
        target: TargetProfile,
        finite_input: bool,
        private_filesystem: bool,
    ) -> Self {
        const BASE_MASK: u16 = class_mask(&[Class::ProcessOutput, Class::ProcessTermination]);
        const WITH_INPUT_MASK: u16 = class_mask(&[
            Class::ProcessOutput,
            Class::ProcessTermination,
            Class::ProcessInput,
        ]);
        const WITH_PRIVATE_FS_MASK: u16 = class_mask(&[
            Class::ProcessOutput,
            Class::ProcessTermination,
            Class::ProcessInput,
            Class::FilesystemContentRead,
            Class::FilesystemContentWrite,
            Class::FilesystemMetadataQuery,
            Class::DirectoryEnumeration,
            Class::FilesystemNamespaceMutation,
            Class::FilesystemMetadataMutation,
        ]);
        let classes_mask = if private_filesystem {
            WITH_PRIVATE_FS_MASK
        } else if finite_input {
            WITH_INPUT_MASK
        } else {
            BASE_MASK
        };
        Self {
            classes_mask,
            target,
            private_filesystem,
        }
    }

    fn check(&self, leaf: &TerminalAuthorityClosureLeaf, subject: &str) -> Result<(), Diagnostic> {
        let scoped: Option<u16> = match leaf.mechanism() {
            TerminalMechanismIdentity::Syscall(call) => {
                if call.target() == self.target && !call.checked_argument_contract().is_zero() {
                    if let Some(mask) =
                        scoped_linux_virtual_memory_syscall(call.target(), call.number())
                    {
                        Some(mask)
                    } else if self.private_filesystem {
                        private_linux_syscall_classes(call).map(class_mask)
                    } else {
                        // The bounded child inherits only fd 0, 1 and 2. Its admitted closure
                        // has no means to open another descriptor. Psi installs that same table.
                        descriptor_system_call(call.target(), i64::from(call.number()))
                            .map(|(_, operation)| descriptor_mask(operation))
                    }
                } else {
                    None
                }
            }
            TerminalMechanismIdentity::NormalizedForeign(foreign) => {
                if foreign.target() == self.target && !foreign.implementation_contract().is_zero() {
                    scoped_foreign_authority(foreign, self.private_filesystem)
                } else {
                    None
                }
            }
            TerminalMechanismIdentity::CompilerIntrinsic(_)
            | TerminalMechanismIdentity::CheckedPhysical(_)
            | TerminalMechanismIdentity::Table { .. } => None,
        };
        if leaf.exercised().is_none() && scoped.is_none() {
            return Err(Diagnostic::error(format!(
                "isolated execution cannot grant unclassified physical authority to `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        // Both the installed provider and the receiving descriptor adapter can
        // require authority. Each must fit the resources supplied to this run.
        let missing = leaf
            .exercised()
            .and_then(|required| {
                first_missing_in_mask(self.classes_mask, class_mask(required.classes()))
            })
            .or_else(|| {
                scoped.and_then(|required| first_missing_in_mask(self.classes_mask, required))
            });
        if let Some(missing) = missing {
            return Err(Diagnostic::error(format!(
                "isolated execution has no {missing:?} grant for `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        if scoped.is_none()
            && !matches!(
                leaf.mechanism(),
                TerminalMechanismIdentity::CompilerIntrinsic(_)
                    | TerminalMechanismIdentity::CheckedPhysical(_)
            )
        {
            return Err(Diagnostic::error(format!(
                "isolated execution has no scoped host adapter for `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        Ok(())
    }
}

const fn descriptor_mask(operation: DescriptorOperation) -> u16 {
    match operation {
        DescriptorOperation::Read => class_mask(&[Class::ProcessInput]),
        DescriptorOperation::Write => class_mask(&[Class::ProcessOutput]),
    }
}

/// Process-private anonymous page allocation (`mmap`/`munmap`) is adapted onto
/// the host's tracked allocation ledger in Psi and confined to the child's own
/// address space in native isolated runs.
const fn scoped_linux_virtual_memory_syscall(target: TargetProfile, number: u32) -> Option<u16> {
    match (target, number) {
        (TargetProfile::LinuxX64, 9 | 11) | (TargetProfile::LinuxArm64, 222 | 215) => Some(0),
        _ => None,
    }
}

/// Standard stream descriptor imports (`_read`/`_write`/`_setmode`, libSystem,
/// glibc) operate on the runner's captured stdin/stdout/stderr pipes. Process-private
/// virtual memory imports (`VirtualAlloc`/`VirtualFree`, `_mmap`/`_munmap`) map onto
/// the host's tracked allocation ledger in Psi and the child's address space natively.
/// Under a private filesystem, confined Windows/POSIX imports also operate strictly
/// beneath the invocation's mapped private root.
fn scoped_foreign_authority(
    foreign: NormalizedForeignTerminalMechanismIdentity,
    private_filesystem: bool,
) -> Option<u16> {
    let target = foreign.target();
    let locator = foreign.locator_identity();
    if let Some((_, operation)) = descriptor_import_by_digest(target, locator) {
        return Some(descriptor_mask(operation));
    }
    if descriptor_mode_import_by_digest(target, locator) {
        return Some(0);
    }
    if let Some(mask) = scoped_virtual_memory_foreign_authority(target, locator) {
        return Some(mask);
    }
    if target.is_wasm() {
        return wasm_foreign_authority(target, locator, private_filesystem);
    }
    if private_filesystem {
        if target.imports_through_pe() {
            return private_windows_filesystem_authority(target, locator);
        }
        if matches!(target, TargetProfile::LinuxX64 | TargetProfile::LinuxArm64) {
            return private_linux_libc_authority(target, locator);
        }
        if matches!(target, TargetProfile::MacosArm64 | TargetProfile::MacosX64) {
            return private_darwin_filesystem_authority(target, locator);
        }
    }
    None
}

fn scoped_virtual_memory_foreign_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<u16> {
    static IMPORTS: OnceLock<Vec<ScopedForeignEntry>> = OnceLock::new();
    let imports = IMPORTS.get_or_init(|| {
        let mut entries = Vec::new();
        for profile in TargetProfile::ALL
            .into_iter()
            .filter(|profile| profile.imports_through_pe())
        {
            for export in [b"VirtualAlloc".as_slice(), b"VirtualFree".as_slice()] {
                let normalized = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::PeByName {
                        library: b"kernel32.dll".to_vec(),
                        export: export.to_vec(),
                    },
                    profile,
                )
                .expect("scoped Windows virtual memory locator");
                entries.push(ScopedForeignEntry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    requires_private_fs: false,
                    mask: 0,
                });
            }
        }
        for profile in [TargetProfile::MacosArm64, TargetProfile::MacosX64] {
            for symbol in [b"_mmap".as_slice(), b"_munmap".as_slice()] {
                let normalized = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::MachODylibSymbol {
                        install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                        symbol: symbol.to_vec(),
                    },
                    profile,
                )
                .expect("scoped Darwin virtual memory locator");
                entries.push(ScopedForeignEntry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    requires_private_fs: false,
                    mask: 0,
                });
            }
        }
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator, false)
}

fn private_linux_libc_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<u16> {
    static IMPORTS: OnceLock<Vec<ScopedForeignEntry>> = OnceLock::new();
    let imports = IMPORTS.get_or_init(|| {
        let rows: &[(TargetProfile, &[u8], &[u8], &[Class])] = &[
            (
                TargetProfile::LinuxX64,
                b"realpath",
                b"GLIBC_2.3",
                &[Class::FilesystemMetadataQuery],
            ),
            (
                TargetProfile::LinuxArm64,
                b"realpath",
                b"GLIBC_2.17",
                &[Class::FilesystemMetadataQuery],
            ),
            (
                TargetProfile::LinuxX64,
                b"__errno_location",
                b"GLIBC_2.2.5",
                &[],
            ),
            (
                TargetProfile::LinuxArm64,
                b"__errno_location",
                b"GLIBC_2.17",
                &[],
            ),
        ];
        let mut entries: Vec<ScopedForeignEntry> = rows
            .iter()
            .map(|&(profile, symbol, version, classes)| {
                let normalized = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::ElfVersioned {
                        object: b"libc.so.6".to_vec(),
                        symbol: symbol.to_vec(),
                        version: version.to_vec(),
                    },
                    profile,
                )
                .expect("confined Linux libc filesystem locator");
                ScopedForeignEntry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    requires_private_fs: false,
                    mask: class_mask(classes),
                }
            })
            .collect();
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator, true)
}

fn private_darwin_filesystem_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<u16> {
    static IMPORTS: OnceLock<Vec<ScopedForeignEntry>> = OnceLock::new();
    let imports = IMPORTS.get_or_init(|| {
        let all_fs = PortableFilesystemAuthorityFacet::ALL.map(Class::from);
        let rows: &[(&[u8], &[Class])] = &[
            (b"_open", &all_fs),
            (b"___open", &all_fs),
            (b"_creat", &all_fs),
            (b"_openat", &all_fs),
            (b"_pread", &[Class::FilesystemContentRead]),
            (b"_pwrite", &[Class::FilesystemContentWrite]),
            (b"_close", &[]),
            (b"_dup", &[]),
            (b"_lseek", &[]),
            (b"_fsync", &[]),
            (b"_fdatasync", &[]),
            (b"_flock", &[]),
            (b"___error", &[]),
            (b"_fstat", &[Class::FilesystemMetadataQuery]),
            (b"_fstatat", &[Class::FilesystemMetadataQuery]),
            (b"_readlink", &[Class::FilesystemMetadataQuery]),
            (b"_realpath", &[Class::FilesystemMetadataQuery]),
            (b"___getdirentries64", &[Class::DirectoryEnumeration]),
            (
                b"_mkdir",
                &[
                    Class::FilesystemNamespaceMutation,
                    Class::FilesystemMetadataMutation,
                ],
            ),
            (b"_rmdir", &[Class::FilesystemNamespaceMutation]),
            (b"_unlink", &[Class::FilesystemNamespaceMutation]),
            (b"_unlinkat", &[Class::FilesystemNamespaceMutation]),
            (b"_rename", &[Class::FilesystemNamespaceMutation]),
            (b"_link", &[Class::FilesystemNamespaceMutation]),
            (b"_symlink", &[Class::FilesystemNamespaceMutation]),
            (b"_chmod", &[Class::FilesystemMetadataMutation]),
            (b"_fchmod", &[Class::FilesystemMetadataMutation]),
            (b"_chown", &[Class::FilesystemMetadataMutation]),
            (b"_lchown", &[Class::FilesystemMetadataMutation]),
            (b"_fchown", &[Class::FilesystemMetadataMutation]),
            (b"_futimens", &[Class::FilesystemMetadataMutation]),
            (
                b"_ftruncate",
                &[
                    Class::FilesystemContentWrite,
                    Class::FilesystemMetadataMutation,
                ],
            ),
        ];
        let mut entries: Vec<ScopedForeignEntry> =
            [TargetProfile::MacosArm64, TargetProfile::MacosX64]
                .into_iter()
                .flat_map(|profile| rows.iter().map(move |row| (profile, row)))
                .map(|(profile, &(symbol, classes))| {
                    let normalized = target::normalize_foreign_locator(
                        ForeignLocatorCandidate::MachODylibSymbol {
                            install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                            symbol: symbol.to_vec(),
                        },
                        profile,
                    )
                    .expect("confined Darwin libSystem filesystem locator");
                    ScopedForeignEntry {
                        target: profile,
                        locator: normalized.identity_digest(),
                        requires_private_fs: false,
                        mask: class_mask(classes),
                    }
                })
                .collect();
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator, true)
}

fn private_windows_filesystem_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<u16> {
    static IMPORTS: OnceLock<Vec<ScopedForeignEntry>> = OnceLock::new();
    let imports = IMPORTS.get_or_init(|| {
        let all_fs = PortableFilesystemAuthorityFacet::ALL.map(Class::from);
        let rows: &[(&[u8], &[u8], &[Class])] = &[
            (b"kernel32.dll", b"CreateFileW", &all_fs),
            (b"kernel32.dll", b"ReOpenFile", &all_fs),
            (
                b"kernel32.dll",
                b"ReadFile",
                &[Class::FilesystemContentRead],
            ),
            (
                b"kernel32.dll",
                b"WriteFile",
                &[Class::FilesystemContentWrite],
            ),
            (b"kernel32.dll", b"CloseHandle", &[]),
            (b"kernel32.dll", b"DuplicateHandle", &[]),
            (b"kernel32.dll", b"GetLastError", &[]),
            (b"kernel32.dll", b"SetLastError", &[]),
            (b"kernel32.dll", b"GetCurrentProcess", &[]),
            (b"kernel32.dll", b"FlushFileBuffers", &[]),
            (b"kernel32.dll", b"SetFilePointerEx", &[]),
            (b"kernel32.dll", b"GetFileType", &[]),
            (b"kernel32.dll", b"WideCharToMultiByte", &[]),
            (b"kernel32.dll", b"LockFileEx", &[]),
            (b"kernel32.dll", b"UnlockFile", &[]),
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
            (
                b"kernel32.dll",
                b"MoveFileExW",
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                b"kernel32.dll",
                b"CreateHardLinkW",
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                b"kernel32.dll",
                b"SetFileTime",
                &[Class::FilesystemMetadataMutation],
            ),
            (
                b"kernel32.dll",
                b"SetFileAttributesW",
                &[Class::FilesystemMetadataMutation],
            ),
            (
                b"kernel32.dll",
                b"GetFileTime",
                &[Class::FilesystemMetadataQuery],
            ),
            (
                b"kernel32.dll",
                b"GetFinalPathNameByHandleW",
                &[Class::FilesystemMetadataQuery],
            ),
            // The locator covers metadata classes and FileFullDirectoryInfo.
            // The mapped worker checks the selected class and output shape.
            (
                b"kernel32.dll",
                b"GetFileInformationByHandleEx",
                &[Class::DirectoryEnumeration, Class::FilesystemMetadataQuery],
            ),
            (
                b"kernel32.dll",
                b"SetFileInformationByHandle",
                &[
                    Class::FilesystemContentWrite,
                    Class::FilesystemMetadataMutation,
                    Class::FilesystemNamespaceMutation,
                ],
            ),
            (b"ntdll.dll", b"RtlNtStatusToDosError", &[]),
            (b"ntdll.dll", b"NtQueryObject", &[]),
            (
                b"ntdll.dll",
                b"NtQueryInformationFile",
                &[Class::FilesystemMetadataQuery],
            ),
            (
                b"ntdll.dll",
                b"NtQueryDirectoryFile",
                &[Class::DirectoryEnumeration],
            ),
            (
                b"ntdll.dll",
                b"NtSetInformationFile",
                &[Class::FilesystemMetadataMutation],
            ),
        ];
        let mut entries: Vec<ScopedForeignEntry> = TargetProfile::ALL
            .into_iter()
            .filter(|profile| profile.imports_through_pe())
            .flat_map(|profile| rows.iter().map(move |row| (profile, row)))
            .map(|(profile, &(library, export, classes))| {
                let normalized = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::PeByName {
                        library: library.to_vec(),
                        export: export.to_vec(),
                    },
                    profile,
                )
                .expect("confined Windows filesystem locator");
                ScopedForeignEntry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    requires_private_fs: false,
                    mask: class_mask(classes),
                }
            })
            .collect();
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator, true)
}

fn wasm_foreign_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
    private_filesystem: bool,
) -> Option<u16> {
    if !matches!(
        target,
        TargetProfile::Wasm32Wasi | TargetProfile::Wasm64Wasi | TargetProfile::Wasm32WasiP2
    ) {
        return None;
    }
    static IMPORTS: OnceLock<Vec<ScopedForeignEntry>> = OnceLock::new();
    let imports = IMPORTS.get_or_init(|| {
        let all_fs = PortableFilesystemAuthorityFacet::ALL.map(Class::from);
        let p1_rows: &[(&str, &str, bool, &[Class])] = &[
            (
                "wasi_snapshot_preview1",
                "fd_write",
                false,
                &[Class::ProcessOutput],
            ),
            (
                "wasi_snapshot_preview1",
                "fd_read",
                false,
                &[Class::ProcessInput],
            ),
            (
                "wasi_snapshot_preview1",
                "proc_exit",
                false,
                &[Class::ProcessTermination],
            ),
            ("wasi_snapshot_preview1", "args_sizes_get", false, &[]),
            ("wasi_snapshot_preview1", "args_get", false, &[]),
            ("wasi_snapshot_preview1", "clock_time_get", false, &[]),
            ("wasi_snapshot_preview1", "poll_oneoff", false, &[]),
            ("wasi_snapshot_preview1", "path_open", true, &all_fs),
            (
                "wasi_snapshot_preview1",
                "fd_pread",
                true,
                &[Class::FilesystemContentRead],
            ),
            (
                "wasi_snapshot_preview1",
                "fd_pwrite",
                true,
                &[Class::FilesystemContentWrite],
            ),
            ("wasi_snapshot_preview1", "fd_close", true, &[]),
            ("wasi_snapshot_preview1", "fd_sync", true, &[]),
            ("wasi_snapshot_preview1", "fd_datasync", true, &[]),
            (
                "wasi_snapshot_preview1",
                "fd_readdir",
                true,
                &[Class::DirectoryEnumeration],
            ),
            (
                "wasi_snapshot_preview1",
                "fd_filestat_get",
                true,
                &[Class::FilesystemMetadataQuery],
            ),
            (
                "wasi_snapshot_preview1",
                "path_filestat_get",
                true,
                &[Class::FilesystemMetadataQuery],
            ),
            (
                "wasi_snapshot_preview1",
                "path_readlink",
                true,
                &[Class::FilesystemMetadataQuery],
            ),
            (
                "wasi_snapshot_preview1",
                "fd_filestat_set_size",
                true,
                &[Class::FilesystemMetadataMutation],
            ),
            (
                "wasi_snapshot_preview1",
                "fd_filestat_set_times",
                true,
                &[Class::FilesystemMetadataMutation],
            ),
            (
                "wasi_snapshot_preview1",
                "path_create_directory",
                true,
                &[
                    Class::FilesystemNamespaceMutation,
                    Class::FilesystemMetadataMutation,
                ],
            ),
            (
                "wasi_snapshot_preview1",
                "path_unlink_file",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi_snapshot_preview1",
                "path_remove_directory",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi_snapshot_preview1",
                "path_rename",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi_snapshot_preview1",
                "path_link",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi_snapshot_preview1",
                "path_symlink",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
        ];
        let p2_rows: &[(&str, &str, bool, &[Class])] = &[
            ("__omega_cabi_mem", "copy_bytes", false, &[]),
            ("__omega_cabi_mem", "read_u32", false, &[]),
            (
                "wasi:cli/stdout@0.2.0",
                "get-stdout",
                false,
                &[Class::ProcessOutput],
            ),
            (
                "wasi:cli/stderr@0.2.0",
                "get-stderr",
                false,
                &[Class::ProcessOutput],
            ),
            (
                "wasi:io/streams@0.2.0",
                "[method]output-stream.blocking-write-and-flush",
                false,
                &[Class::ProcessOutput],
            ),
            (
                "wasi:io/streams@0.2.0",
                "[resource-drop]output-stream",
                false,
                &[Class::ProcessOutput],
            ),
            (
                "wasi:cli/stdin@0.2.0",
                "get-stdin",
                false,
                &[Class::ProcessInput],
            ),
            (
                "wasi:io/streams@0.2.0",
                "[method]input-stream.blocking-read",
                false,
                &[Class::ProcessInput],
            ),
            (
                "wasi:io/streams@0.2.0",
                "[resource-drop]input-stream",
                false,
                &[Class::ProcessInput],
            ),
            (
                "wasi:cli/exit@0.2.0",
                "exit",
                false,
                &[Class::ProcessTermination],
            ),
            ("wasi:cli/environment@0.2.0", "get-arguments", false, &[]),
            ("wasi:clocks/monotonic-clock@0.2.0", "now", false, &[]),
            (
                "wasi:clocks/monotonic-clock@0.2.0",
                "subscribe-duration",
                false,
                &[],
            ),
            ("wasi:clocks/wall-clock@0.2.0", "now", false, &[]),
            ("wasi:io/poll@0.2.0", "[method]pollable.block", false, &[]),
            ("wasi:io/poll@0.2.0", "[resource-drop]pollable", false, &[]),
            ("wasi:io/error@0.2.0", "[resource-drop]error", false, &[]),
            (
                "wasi:filesystem/preopens@0.2.0",
                "get-directories",
                true,
                &[],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[resource-drop]descriptor",
                true,
                &[],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[resource-drop]directory-entry-stream",
                true,
                &[],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.sync",
                true,
                &[],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.sync-data",
                true,
                &[],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.open-at",
                true,
                &all_fs,
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.read",
                true,
                &[Class::FilesystemContentRead],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.write",
                true,
                &[Class::FilesystemContentWrite],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.read-directory",
                true,
                &[Class::DirectoryEnumeration],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]directory-entry-stream.read-directory-entry",
                true,
                &[Class::DirectoryEnumeration],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.stat",
                true,
                &[Class::FilesystemMetadataQuery],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.stat-at",
                true,
                &[Class::FilesystemMetadataQuery],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.readlink-at",
                true,
                &[Class::FilesystemMetadataQuery],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.set-size",
                true,
                &[Class::FilesystemMetadataMutation],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.set-times",
                true,
                &[Class::FilesystemMetadataMutation],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.create-directory-at",
                true,
                &[
                    Class::FilesystemNamespaceMutation,
                    Class::FilesystemMetadataMutation,
                ],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.link-at",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.remove-directory-at",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.rename-at",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.symlink-at",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
            (
                "wasi:filesystem/types@0.2.0",
                "[method]descriptor.unlink-file-at",
                true,
                &[Class::FilesystemNamespaceMutation],
            ),
        ];

        let mut entries = Vec::with_capacity(p1_rows.len() * 2 + p2_rows.len());
        for profile in [TargetProfile::Wasm32Wasi, TargetProfile::Wasm64Wasi] {
            for &(module, name, requires_private_fs, classes) in p1_rows {
                let normalized = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::WasmImport {
                        module: module.as_bytes().to_vec(),
                        name: name.as_bytes().to_vec(),
                    },
                    profile,
                )
                .expect("confined WASI Preview 1 locator");
                entries.push(ScopedForeignEntry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    requires_private_fs,
                    mask: class_mask(classes),
                });
            }
        }
        for &(module, name, requires_private_fs, classes) in p2_rows {
            let normalized = target::normalize_foreign_locator(
                ForeignLocatorCandidate::WasmImport {
                    module: module.as_bytes().to_vec(),
                    name: name.as_bytes().to_vec(),
                },
                TargetProfile::Wasm32WasiP2,
            )
            .expect("confined WASI Preview 2 locator");
            entries.push(ScopedForeignEntry {
                target: TargetProfile::Wasm32WasiP2,
                locator: normalized.identity_digest(),
                requires_private_fs,
                mask: class_mask(classes),
            });
        }
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator, private_filesystem)
}

impl AdmittedNativeProviders<'_> {
    pub fn check_isolated_execution_grant(
        &self,
        grant: &IsolatedExecutionGrant,
    ) -> Result<(), Vec<Diagnostic>> {
        if !self.installed_interrupts.scopes().is_empty() {
            return Err(vec![
                Diagnostic::error(
                    "isolated execution has no grant for host interrupt installation",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        let review = self.terminal_authority_closure_review();
        for leaf in review.leaves() {
            let subject = review
                .identities()
                .text(leaf.subject_identity())
                .unwrap_or_default();
            grant.check(leaf, subject).map_err(|error| vec![error])?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
