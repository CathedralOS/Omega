//! Physical effects when an isolated runner confines the selected host import.
use semantic_vocabulary::{PortableFilesystemAuthorityFacet, TerminalAuthorityClass as Class};
use std::sync::OnceLock;
use target::{ForeignLocatorCandidate, ForeignLocatorIdentityDigest, TargetProfile};
// Packs `TerminalAuthorityClass` tags into a u16 bitmask so grant checks
// reduce to `required & !granted` and `trailing_zeros` indexes `Class::ALL`.
pub const fn class_mask(classes: &[Class]) -> u16 {
    let mut mask = 0u16;
    let mut index = 0usize;
    while index < classes.len() {
        mask |= 1u16 << classes[index].canonical_tag();
        index += 1;
    }
    mask
}

pub(super) struct ScopedForeignEntry {
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
    pub(super) requires_private_fs: bool, // True when the runner must have mapped a private filesystem root before allowing this import.
    pub(super) mask: u16, // Bitmask of `TerminalAuthorityClass` tags required by this import.
}

fn sort_scoped_foreign_entries(entries: &mut [ScopedForeignEntry]) {
    entries.sort_unstable_by_key(|entry| (entry.locator.as_bytes(), entry.target as u8));
}

fn lookup_scoped_foreign_entry(
    entries: &'static [ScopedForeignEntry],
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static ScopedForeignEntry> {
    entries
        .binary_search_by_key(&(locator.as_bytes(), target as u8), |entry| {
            (entry.locator.as_bytes(), entry.target as u8)
        })
        .ok()
        .map(|index| &entries[index])
}

pub(super) fn classes(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static ScopedForeignEntry> {
    if let Some(mask) = scoped_virtual_memory_foreign_authority(target, locator) {
        return Some(mask);
    }
    if target.is_wasm() {
        return wasm_foreign_authority(target, locator);
    }
    {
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
) -> Option<&'static ScopedForeignEntry> {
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
    lookup_scoped_foreign_entry(imports, target, locator)
}

fn private_linux_libc_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static ScopedForeignEntry> {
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
                    requires_private_fs: true,
                    mask: class_mask(classes),
                }
            })
            .collect();
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator)
}

fn private_darwin_filesystem_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static ScopedForeignEntry> {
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
                        requires_private_fs: true,
                        mask: class_mask(classes),
                    }
                })
                .collect();
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator)
}

fn private_windows_filesystem_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static ScopedForeignEntry> {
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
                    requires_private_fs: true,
                    mask: class_mask(classes),
                }
            })
            .collect();
        sort_scoped_foreign_entries(&mut entries);
        entries
    });
    lookup_scoped_foreign_entry(imports, target, locator)
}

fn wasm_foreign_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<&'static ScopedForeignEntry> {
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
    lookup_scoped_foreign_entry(imports, target, locator)
}
