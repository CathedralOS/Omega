//! Reconcile the selected entry's physical operations with the resources that
//! the receiving executor will establish before invoking it.
use crate::AdmittedNativeProviders;
use crate::terminal_authority_policy::private_linux_syscall_authority;
use diagnostics::Diagnostic;
use runtime_abi::{
    DescriptorOperation, descriptor_import_by_digest, descriptor_mode_import_by_digest,
    descriptor_system_call,
};
use semantic_vocabulary::{
    PortableFilesystemAuthorityFacet, TerminalAuthorityClass as Class, TerminalAuthorityDisposition,
};
use std::sync::OnceLock;
use target::{ForeignLocatorCandidate, ForeignLocatorIdentityDigest, TargetProfile};
use terminal_authority_receipts::{
    NormalizedForeignTerminalMechanismIdentity, TerminalAuthorityClosureLeaf,
    TerminalMechanismIdentity,
};

#[derive(Debug, Clone)]
pub struct IsolatedExecutionGrant {
    classes: TerminalAuthorityDisposition,
    target: TargetProfile,
    private_filesystem: bool,
}

impl IsolatedExecutionGrant {
    /// The runner captures stdout and stderr and contains process termination.
    pub fn captured_process(
        target: TargetProfile,
        finite_input: bool,
        private_filesystem: bool,
    ) -> Self {
        let mut classes = vec![Class::ProcessOutput, Class::ProcessTermination];
        if finite_input || private_filesystem {
            classes.push(Class::ProcessInput);
        }
        if private_filesystem {
            classes.extend(
                PortableFilesystemAuthorityFacet::ALL
                    .into_iter()
                    .map(Class::from),
            );
        }
        Self {
            classes: TerminalAuthorityDisposition::from_classes(classes),
            target,
            private_filesystem,
        }
    }

    fn check(&self, leaf: &TerminalAuthorityClosureLeaf, subject: &str) -> Result<(), Diagnostic> {
        let scoped = match leaf.mechanism() {
            TerminalMechanismIdentity::Syscall(call)
                if call.target() == self.target && !call.checked_argument_contract().is_zero() =>
            {
                if self.private_filesystem {
                    private_linux_syscall_authority(call)
                } else {
                    // The bounded child inherits only fd 0, 1 and 2. Its admitted closure
                    // has no means to open another descriptor. Psi installs that same table.
                    descriptor_system_call(call.target(), i64::from(call.number())).map(
                        |(_, operation)| {
                            TerminalAuthorityDisposition::from_classes([match operation {
                                DescriptorOperation::Read => Class::ProcessInput,
                                DescriptorOperation::Write => Class::ProcessOutput,
                            }])
                        },
                    )
                }
            }
            TerminalMechanismIdentity::NormalizedForeign(foreign)
                if foreign.target() == self.target
                    && !foreign.implementation_contract().is_zero() =>
            {
                scoped_foreign_authority(foreign, self.private_filesystem)
            }
            _ => None,
        };
        if leaf.exercised().is_none() && scoped.is_none() {
            return Err(Diagnostic::error(format!(
                "isolated execution cannot grant unclassified physical authority to `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        // Both the installed provider and the receiving descriptor adapter can
        // require authority. Each must fit the resources supplied to this run.
        if let Some(missing) = leaf
            .exercised()
            .into_iter()
            .chain(scoped.as_ref())
            .find_map(|required| self.classes.first_missing_class(required))
        {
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

/// Standard stream descriptor imports (`_read`/`_write`/`_setmode`, libSystem,
/// glibc) operate on the runner's captured stdin/stdout/stderr pipes. Under a
/// private filesystem, confined Windows imports also operate strictly beneath
/// the invocation's mapped private root.
fn scoped_foreign_authority(
    foreign: NormalizedForeignTerminalMechanismIdentity,
    private_filesystem: bool,
) -> Option<TerminalAuthorityDisposition> {
    let target = foreign.target();
    let locator = foreign.locator_identity();
    if let Some((_, operation)) = descriptor_import_by_digest(target, locator) {
        return Some(TerminalAuthorityDisposition::from_classes([
            match operation {
                DescriptorOperation::Read => Class::ProcessInput,
                DescriptorOperation::Write => Class::ProcessOutput,
            },
        ]));
    }
    if descriptor_mode_import_by_digest(target, locator) {
        return Some(TerminalAuthorityDisposition::from_classes([]));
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

fn private_linux_libc_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<TerminalAuthorityDisposition> {
    struct Entry {
        target: TargetProfile,
        locator: ForeignLocatorIdentityDigest,
        disposition: TerminalAuthorityDisposition,
    }
    static IMPORTS: OnceLock<Vec<Entry>> = OnceLock::new();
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
        rows.iter()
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
                Entry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    disposition: TerminalAuthorityDisposition::from_classes(
                        classes.iter().copied(),
                    ),
                }
            })
            .collect()
    });
    imports
        .iter()
        .find(|entry| entry.target == target && entry.locator == locator)
        .map(|entry| entry.disposition.clone())
}

fn private_darwin_filesystem_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<TerminalAuthorityDisposition> {
    struct Entry {
        target: TargetProfile,
        locator: ForeignLocatorIdentityDigest,
        disposition: TerminalAuthorityDisposition,
    }
    static IMPORTS: OnceLock<Vec<Entry>> = OnceLock::new();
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
                Entry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    disposition: TerminalAuthorityDisposition::from_classes(
                        classes.iter().copied(),
                    ),
                }
            })
            .collect()
    });
    imports
        .iter()
        .find(|entry| entry.target == target && entry.locator == locator)
        .map(|entry| entry.disposition.clone())
}

fn private_windows_filesystem_authority(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<TerminalAuthorityDisposition> {
    struct Entry {
        target: TargetProfile,
        locator: ForeignLocatorIdentityDigest,
        disposition: TerminalAuthorityDisposition,
    }
    static IMPORTS: OnceLock<Vec<Entry>> = OnceLock::new();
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
        TargetProfile::ALL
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
                Entry {
                    target: profile,
                    locator: normalized.identity_digest(),
                    disposition: TerminalAuthorityDisposition::from_classes(
                        classes.iter().copied(),
                    ),
                }
            })
            .collect()
    });
    imports
        .iter()
        .find(|entry| entry.target == target && entry.locator == locator)
        .map(|entry| entry.disposition.clone())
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
