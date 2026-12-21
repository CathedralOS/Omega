// Support module classifying reviewed Windows PE imports by physical API
// behavior rather than authored source names.

#[cfg(test)]
use semantic_vocabulary::PortableFilesystemAuthorityFacet as Facet;
#[cfg(test)]
use semantic_vocabulary::TerminalAuthorityClass as Class;
use semantic_vocabulary::TerminalAuthorityDisposition;
use terminal_authority_receipts::{
    NormalizedForeignArgumentContract, NormalizedForeignTerminalMechanismIdentity,
};

use super::TerminalAuthorityPolicyRow;

pub(super) fn mechanism_row(
    foreign: NormalizedForeignTerminalMechanismIdentity,
) -> Option<TerminalAuthorityPolicyRow> {
    if !foreign.target().imports_through_pe()
        || foreign.implementation_contract().is_zero()
        || foreign.argument_contract() != NormalizedForeignArgumentContract::AdmittedPlan
    {
        return None;
    }
    let classes = host_provider_inputs::capabilities::HostImport::new(
        foreign.target(),
        foreign.locator_identity(),
    )
    .reviewed_classes()?;
    Some(TerminalAuthorityPolicyRow::new(
        foreign.into(),
        TerminalAuthorityDisposition::from_classes(classes.iter().copied()),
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
