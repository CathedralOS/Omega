//! Classifies reviewed Windows operations by behavior, not authored names.
//!
//! Error-state access, local handle representation and text conversion need
//! no closed terminal class. File-information queries remain metadata
//! queries; querying an I/O mode does not justify an empty row for every
//! information class. Generic reads can consume console input and echo it;
//! generic writes can produce console output. Their rows list those classes
//! beside content access. Every emitted key includes the admitted calling plan;
//! storage custody stays separate.
//!
//! The portable open cohort conservatively permits all six filesystem facets.
//! Neither an attribute-only spelling nor its declared reach narrows CreateFileW
//! here. DuplicateHandle may close its source and CloseHandle accepts objects
//! beyond files: both stay unclassified until checked argument/lifecycle
//! evidence shows a distinct constrained use. Generic CRT reads and writes also
//! stay unclassified: their descriptors can name consoles, and invalid arguments
//! can call an application-selected parameter handler. Neither a
//! filesystem-only row nor a guessed handler union is justified.

use std::sync::OnceLock;

#[cfg(test)]
use semantic_vocabulary::PortableFilesystemAuthorityFacet as Facet;
use semantic_vocabulary::{TerminalAuthorityClass as Class, TerminalAuthorityDisposition};
use terminal_authority_receipts::{
    NormalizedForeignArgumentContract, NormalizedForeignTerminalMechanismIdentity,
};

use super::TerminalAuthorityPolicyRow;

const FILESYSTEM_ALL: &[Class] = &[
    Class::FilesystemContentRead,
    Class::FilesystemContentWrite,
    Class::FilesystemMetadataQuery,
    Class::DirectoryEnumeration,
    Class::FilesystemNamespaceMutation,
    Class::FilesystemMetadataMutation,
];

struct ReviewedImport {
    locator: target::ForeignLocatorIdentityDigest,
    classes: &'static [Class],
}

/// Fixed native API meanings, not grants derived from source effects. The
/// import's complete normalized locator includes target and case-sensitive
/// export bytes. An unrecognized DLL/export never supplies a row.
fn reviewed_imports() -> &'static [ReviewedImport] {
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

pub(super) fn mechanism_row(
    foreign: NormalizedForeignTerminalMechanismIdentity,
) -> Option<TerminalAuthorityPolicyRow> {
    if !foreign.target().imports_through_pe()
        || foreign.implementation_contract().is_zero()
        || foreign.argument_contract() != NormalizedForeignArgumentContract::AdmittedPlan
    {
        return None;
    }
    let imports = reviewed_imports();
    let index = imports
        .binary_search_by_key(&foreign.locator_identity().as_bytes(), |import| {
            import.locator.as_bytes()
        })
        .ok()?;
    Some(TerminalAuthorityPolicyRow::new(
        foreign.into(),
        TerminalAuthorityDisposition::from_classes(imports[index].classes.iter().copied()),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::BoundaryCallingPlanCommitment;
    use semantic_vocabulary::TerminalAuthorityClass;
    use terminal_authority_receipts::CheckedSyscallArgumentContractIdentity;

    fn imported(
        library: &[u8],
        export: &[u8],
        contract: u8,
    ) -> NormalizedForeignTerminalMechanismIdentity {
        let locator = target::normalize_foreign_locator(
            target::ForeignLocatorCandidate::PeByName {
                library: library.to_vec(),
                export: export.to_vec(),
            },
            target::TargetProfile::WindowsX64,
        )
        .unwrap();
        NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
            &locator,
            BoundaryCallingPlanCommitment::from_digest([contract; 32]),
        )
    }

    #[test]
    fn reviewed_error_observation_is_explicitly_empty() {
        let mechanism = imported(b"kernel32.dll", b"GetLastError", 1);
        let row = mechanism_row(mechanism).unwrap();
        assert_eq!(row.mechanism, mechanism.into());
        assert!(row.disposition.classes().is_empty());
    }

    #[test]
    fn wrong_dll_export_and_unproved_handle_operations_stay_unknown() {
        for (library, export) in [
            (b"other.dll".as_slice(), b"GetLastError".as_slice()),
            (b"kernel32.dll", b"getlasterror"),
            (b"kernel32.dll", b"UnknownOperation"),
            (b"kernel32.dll", b"DuplicateHandle"),
            (b"kernel32.dll", b"CloseHandle"),
        ] {
            assert!(mechanism_row(imported(library, export, 1)).is_none());
        }
    }

    #[test]
    fn metadata_queries_do_not_inherit_an_empty_declared_reach() {
        let row = mechanism_row(imported(b"ntdll.dll", b"NtQueryInformationFile", 1)).unwrap();
        assert_eq!(
            row.disposition.classes(),
            [TerminalAuthorityClass::FilesystemMetadataQuery]
        );
        let open = mechanism_row(imported(b"kernel32.dll", b"CreateFileW", 1)).unwrap();
        assert_eq!(open.disposition.classes().len(), 6);
    }

    #[test]
    fn reviewed_host_operations_keep_the_windows_import_and_its_classes() {
        let read = imported(b"kernel32.dll", b"ReadFile", 1);
        let row = super::super::reviewed_host_operation(read.into()).unwrap();
        assert_eq!(row.mechanism, read.into());
        assert!(
            row.disposition
                .classes()
                .contains(&Class::FilesystemContentRead)
        );
        assert!(row.disposition.classes().contains(&Class::ProcessInput));
        assert!(row.disposition.classes().contains(&Class::ProcessOutput));
        assert!(
            super::super::reviewed_host_operation(imported(b"other.dll", b"ReadFile", 1).into(),)
                .is_none()
        );

        let open = imported(b"ntdll.dll", b"NtOpenFile", 1);
        let row = super::super::reviewed_host_operation(open.into()).unwrap();
        assert_eq!(row.mechanism, open.into());
        assert_eq!(
            row.disposition,
            TerminalAuthorityDisposition::from_filesystem_facets(Facet::ALL)
        );

        // These actual system imports previously entered the Time and Console
        // cohorts after filesystem lookup. Preserve their physical meanings
        // while preventing those method names from classifying other exports.
        for (export, classes) in [
            (b"Sleep".as_slice(), &[][..]),
            (b"ExitProcess", &[Class::ProcessTermination]),
        ] {
            let row =
                super::super::reviewed_host_operation(imported(b"kernel32.dll", export, 1).into())
                    .unwrap();
            assert_eq!(
                row.disposition,
                TerminalAuthorityDisposition::from_classes(classes.iter().copied())
            );
            assert!(
                super::super::reviewed_host_operation(imported(b"other.dll", export, 1).into(),)
                    .is_none()
            );
        }
    }

    #[test]
    fn unconstrained_console_capable_imports_cannot_earn_filesystem_only_admission() {
        let filesystem_only = TerminalAuthorityDisposition::from_filesystem_facets(Facet::ALL);
        for export in [b"ReadFile".as_slice(), b"WriteFile".as_slice()] {
            let row = mechanism_row(imported(b"kernel32.dll", export, 1)).unwrap();
            assert!(!filesystem_only.contains_all(&row.disposition));
            assert!(row.disposition.classes().contains(&Class::ProcessOutput));
        }
        // No complete argument/handler contract is claimed for generic CRT
        // descriptors. Refusal must not be replaced by a filesystem-only row.
        for export in [b"_read".as_slice(), b"_write"] {
            assert!(
                super::super::reviewed_host_operation(imported(b"msvcrt.dll", export, 1).into(),)
                    .is_none()
            );
        }
    }

    #[test]
    fn thread_and_wait_wake_imports_classify_with_empty_authority_classes() {
        for (library, export) in [
            (b"kernel32.dll".as_slice(), b"CreateThread".as_slice()),
            (b"kernel32.dll", b"WaitForSingleObject"),
            (b"kernel32.dll", b"GetSystemInfo"),
            (b"kernel32.dll", b"GetLogicalProcessorInformation"),
            (b"api-ms-win-core-synch-l1-2-0.dll", b"WaitOnAddress"),
            (b"api-ms-win-core-synch-l1-2-0.dll", b"WakeByAddressSingle"),
            (b"api-ms-win-core-synch-l1-2-0.dll", b"WakeByAddressAll"),
        ] {
            let row = mechanism_row(imported(library, export, 1)).unwrap();
            assert!(row.disposition.classes().is_empty());
            assert!(mechanism_row(imported(b"other.dll", export, 1)).is_none());
        }
    }

    #[test]
    fn calling_contracts_keep_distinct_keys_and_cannot_assert_narrowing() {
        let first = imported(b"kernel32.dll", b"GetLastError", 1);
        let second = imported(b"kernel32.dll", b"GetLastError", 2);
        assert_ne!(
            mechanism_row(first).unwrap().mechanism,
            mechanism_row(second).unwrap().mechanism
        );
        assert!(mechanism_row(imported(b"kernel32.dll", b"GetLastError", 0)).is_none());
        assert!(
            mechanism_row(first.with_checked_argument_contract(
                CheckedSyscallArgumentContractIdentity::from_digest([3; 32]),
            ))
            .is_none()
        );
    }
}
