// Unit tests for `IsolatedExecutionGrant` checks across Linux syscalls/libc,
// Windows PE imports, Darwin libSystem, and WASI Preview 1/2.

use super::*;
use build_providers::plans::BoundaryCallingPlanCommitment;
use terminal_authority_receipts::{
    CheckedSyscallArgumentContractIdentity, SyscallTerminalMechanismIdentity,
    TerminalAuthorityClosureLeafOrigin,
};

#[test]
fn a_selected_provider_and_its_descriptor_adapter_each_require_their_grant() {
    let target = TargetProfile::LinuxX64;
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = identities.intern("Bytes::read");
    let call = SyscallTerminalMechanismIdentity::new(
        target,
        0,
        CheckedSyscallArgumentContractIdentity::from_digest([3; 32]),
    );
    let leaf = |class| {
        TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            call.into(),
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            Some(TerminalAuthorityDisposition::from_classes([class])),
            None,
        )
        .unwrap()
    };
    let output = leaf(Class::ProcessOutput);
    let without_input = IsolatedExecutionGrant::captured_process(target, false, false);
    assert!(
        without_input
            .check(&output, "Bytes::read")
            .unwrap_err()
            .message
            .contains("ProcessInput")
    );
    let with_input = IsolatedExecutionGrant::captured_process(target, true, false);
    with_input.check(&output, "Bytes::read").unwrap();
    let filesystem = leaf(Class::FilesystemContentRead);
    assert!(
        with_input
            .check(&filesystem, "Bytes::read")
            .unwrap_err()
            .message
            .contains("FilesystemContentRead")
    );
}

#[test]
fn windows_standard_streams_and_confined_private_filesystem_require_matching_grants() {
    let target = TargetProfile::WindowsX64;
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = identities.intern("Win::op");
    let pe_leaf = |library: &[u8], export: &[u8], exercised: Option<&[Class]>| {
        let locator = target::normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: library.to_vec(),
                export: export.to_vec(),
            },
            target,
        )
        .unwrap();
        let mechanism = NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
            &locator,
            BoundaryCallingPlanCommitment::from_digest([4; 32]),
        );
        TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            mechanism.into(),
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            exercised
                .map(|classes| TerminalAuthorityDisposition::from_classes(classes.iter().copied())),
            None,
        )
        .unwrap()
    };
    let without_input = IsolatedExecutionGrant::captured_process(target, false, false);
    let with_input = IsolatedExecutionGrant::captured_process(target, true, false);
    let with_private_fs = IsolatedExecutionGrant::captured_process(target, true, true);

    let crt_read = pe_leaf(b"msvcrt.dll", b"_read", None);
    let crt_write = pe_leaf(b"msvcrt.dll", b"_write", None);
    let crt_setmode = pe_leaf(b"msvcrt.dll", b"_setmode", None);
    assert!(
        without_input
            .check(&crt_read, "Streams::read")
            .unwrap_err()
            .message
            .contains("ProcessInput")
    );
    with_input.check(&crt_read, "Streams::read").unwrap();
    without_input.check(&crt_write, "Streams::write").unwrap();
    without_input
        .check(&crt_setmode, "Streams::setmode")
        .unwrap();

    let create_file = pe_leaf(
        b"kernel32.dll",
        b"CreateFileW",
        Some(&PortableFilesystemAuthorityFacet::ALL.map(Class::from)),
    );
    assert!(
        with_input
            .check(&create_file, "WinFs::create_file")
            .unwrap_err()
            .message
            .contains("Filesystem")
    );
    with_private_fs
        .check(&create_file, "WinFs::create_file")
        .unwrap();

    // Unconfined Windows operations remain rejected even with private_filesystem = true.
    for (library, export) in [
        (b"kernel32.dll".as_slice(), b"CreatePipe".as_slice()),
        (b"ntdll.dll", b"NtOpenFile"),
        (b"kernel32.dll", b"GetCurrentProcessId"),
    ] {
        let rejected = pe_leaf(library, export, None);
        assert!(
            with_private_fs.check(&rejected, "Win::unconfined").is_err(),
            "{} should stay rejected",
            String::from_utf8_lossy(export)
        );
    }
}

#[test]
fn linux_realpath_and_darwin_private_filesystem_require_matching_grants() {
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = identities.intern("Posix::op");
    let leaf = |target, candidate, exercised: Option<&[Class]>| {
        let locator = target::normalize_foreign_locator(candidate, target).unwrap();
        let mechanism = NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
            &locator,
            BoundaryCallingPlanCommitment::from_digest([5; 32]),
        );
        TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            mechanism.into(),
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            exercised
                .map(|classes| TerminalAuthorityDisposition::from_classes(classes.iter().copied())),
            None,
        )
        .unwrap()
    };

    let linux_plain =
        IsolatedExecutionGrant::captured_process(TargetProfile::LinuxX64, true, false);
    let linux_private =
        IsolatedExecutionGrant::captured_process(TargetProfile::LinuxX64, true, true);
    let realpath = leaf(
        TargetProfile::LinuxX64,
        ForeignLocatorCandidate::ElfVersioned {
            object: b"libc.so.6".to_vec(),
            symbol: b"realpath".to_vec(),
            version: b"GLIBC_2.3".to_vec(),
        },
        Some(&[Class::FilesystemMetadataQuery]),
    );
    let errno = leaf(
        TargetProfile::LinuxX64,
        ForeignLocatorCandidate::ElfVersioned {
            object: b"libc.so.6".to_vec(),
            symbol: b"__errno_location".to_vec(),
            version: b"GLIBC_2.2.5".to_vec(),
        },
        Some(&[]),
    );
    assert!(
        linux_plain
            .check(&realpath, "PosixCanonicalLibc::resolve")
            .is_err()
    );
    assert!(linux_plain.check(&errno, "PosixErrno::slot").is_err());
    linux_private
        .check(&realpath, "PosixCanonicalLibc::resolve")
        .unwrap();
    linux_private.check(&errno, "PosixErrno::slot").unwrap();

    let darwin_plain =
        IsolatedExecutionGrant::captured_process(TargetProfile::MacosArm64, true, false);
    let darwin_private =
        IsolatedExecutionGrant::captured_process(TargetProfile::MacosArm64, true, true);
    let darwin_open = leaf(
        TargetProfile::MacosArm64,
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
            symbol: b"_open".to_vec(),
        },
        Some(&PortableFilesystemAuthorityFacet::ALL.map(Class::from)),
    );
    let darwin_realpath = leaf(
        TargetProfile::MacosArm64,
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
            symbol: b"_realpath".to_vec(),
        },
        Some(&[Class::FilesystemMetadataQuery]),
    );
    assert!(darwin_plain.check(&darwin_open, "Darwin::open").is_err());
    darwin_private.check(&darwin_open, "Darwin::open").unwrap();
    darwin_private
        .check(&darwin_realpath, "Darwin::realpath")
        .unwrap();

    for symbol in [b"_getpid".as_slice(), b"_socket", b"_poll"] {
        let rejected = leaf(
            TargetProfile::MacosArm64,
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                symbol: symbol.to_vec(),
            },
            None,
        );
        assert!(
            darwin_private
                .check(&rejected, "Darwin::unconfined")
                .is_err(),
            "{} should stay rejected",
            String::from_utf8_lossy(symbol)
        );
    }
}

#[test]
fn wasi_streams_and_private_filesystem_respect_isolated_grants() {
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = identities.intern("Wasi::op");
    let mut leaf =
        |target: TargetProfile, module: &str, name: &str, exercised: Option<&[Class]>| {
            let locator = target::normalize_foreign_locator(
                ForeignLocatorCandidate::WasmImport {
                    module: module.as_bytes().to_vec(),
                    name: name.as_bytes().to_vec(),
                },
                target,
            )
            .unwrap();
            let identity = identities.intern(&format!("{module}::{name}"));
            TerminalAuthorityClosureLeaf::new(
                build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
                requirement,
                identity,
                build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
                NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                    &locator,
                    BoundaryCallingPlanCommitment::from_digest([3; 32]),
                )
                .into(),
                TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
                exercised.map(|classes| {
                    TerminalAuthorityDisposition::from_classes(classes.iter().copied())
                }),
                None,
            )
            .unwrap()
        };

    let wasi_plain =
        IsolatedExecutionGrant::captured_process(TargetProfile::Wasm32Wasi, false, false);
    let wasi_private =
        IsolatedExecutionGrant::captured_process(TargetProfile::Wasm32Wasi, true, true);
    let fd_write = leaf(
        TargetProfile::Wasm32Wasi,
        "wasi_snapshot_preview1",
        "fd_write",
        Some(&[Class::ProcessOutput]),
    );
    let path_open = leaf(
        TargetProfile::Wasm32Wasi,
        "wasi_snapshot_preview1",
        "path_open",
        Some(&PortableFilesystemAuthorityFacet::ALL.map(Class::from)),
    );
    let arbitrary = leaf(TargetProfile::Wasm32Wasi, "env", "host_escape", None);
    wasi_plain.check(&fd_write, "Wasi::stdout").unwrap();
    assert!(wasi_plain.check(&path_open, "Wasi::open").is_err());
    assert!(wasi_plain.check(&arbitrary, "Env::escape").is_err());
    wasi_private.check(&path_open, "Wasi::open").unwrap();
    assert!(wasi_private.check(&arbitrary, "Env::escape").is_err());

    // Freestanding targets never receive ambient WASI grants.
    let free_grant =
        IsolatedExecutionGrant::captured_process(TargetProfile::Wasm32Freestanding, true, true);
    let free_fd_write = leaf(
        TargetProfile::Wasm32Freestanding,
        "wasi_snapshot_preview1",
        "fd_write",
        Some(&[Class::ProcessOutput]),
    );
    assert!(free_grant.check(&free_fd_write, "Wasi::stdout").is_err());
}

#[test]
fn scoped_virtual_memory_operations_are_admitted_without_ambient_grants() {
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = identities.intern("OsPageMemory::op");
    let foreign_leaf = |target: TargetProfile,
                        candidate: ForeignLocatorCandidate,
                        contract: [u8; 32],
                        exercised: Option<&[Class]>| {
        let locator = target::normalize_foreign_locator(candidate, target).unwrap();
        let mechanism = NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
            &locator,
            BoundaryCallingPlanCommitment::from_digest(contract),
        );
        TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            mechanism.into(),
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            exercised
                .map(|classes| TerminalAuthorityDisposition::from_classes(classes.iter().copied())),
            None,
        )
        .unwrap()
    };

    for target in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
        let grant = IsolatedExecutionGrant::captured_process(target, false, false);
        for export in [b"VirtualAlloc".as_slice(), b"VirtualFree".as_slice()] {
            let allowed = foreign_leaf(
                target,
                ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: export.to_vec(),
                },
                [7; 32],
                None,
            );
            grant.check(&allowed, "WindowsVirtualMemoryIo").unwrap();

            // Ungranted exercised classes remain refused even for scoped virtual memory imports.
            let ungranted_class = foreign_leaf(
                target,
                ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: export.to_vec(),
                },
                [7; 32],
                Some(&[Class::RootMemoryAccess]),
            );
            assert!(
                grant
                    .check(&ungranted_class, "WindowsVirtualMemoryIo")
                    .is_err()
            );
        }
        // Unscoped virtual memory operations (e.g. VirtualProtect) and wrong DLLs fail closed.
        for (library, export) in [
            (b"kernel32.dll".as_slice(), b"VirtualProtect".as_slice()),
            (b"other.dll", b"VirtualAlloc"),
        ] {
            let rejected = foreign_leaf(
                target,
                ForeignLocatorCandidate::PeByName {
                    library: library.to_vec(),
                    export: export.to_vec(),
                },
                [7; 32],
                None,
            );
            assert!(grant.check(&rejected, "WindowsVirtualMemoryIo").is_err());
        }
    }

    for target in [TargetProfile::MacosArm64, TargetProfile::MacosX64] {
        let grant = IsolatedExecutionGrant::captured_process(target, false, false);
        for symbol in [b"_mmap".as_slice(), b"_munmap".as_slice()] {
            let allowed = foreign_leaf(
                target,
                ForeignLocatorCandidate::MachODylibSymbol {
                    install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                    symbol: symbol.to_vec(),
                },
                [8; 32],
                None,
            );
            grant.check(&allowed, "DarwinVirtualMemoryIo").unwrap();
        }
        let mprotect = foreign_leaf(
            target,
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                symbol: b"_mprotect".to_vec(),
            },
            [8; 32],
            None,
        );
        assert!(grant.check(&mprotect, "DarwinVirtualMemoryIo").is_err());
    }

    for (target, allowed_numbers, rejected_number) in [
        (TargetProfile::LinuxX64, [9u32, 11], 10u32),
        (TargetProfile::LinuxArm64, [222u32, 215], 226u32),
    ] {
        let grant = IsolatedExecutionGrant::captured_process(target, false, false);
        for number in allowed_numbers {
            let call = SyscallTerminalMechanismIdentity::new(
                target,
                number,
                CheckedSyscallArgumentContractIdentity::from_digest([9; 32]),
            );
            let leaf = TerminalAuthorityClosureLeaf::new(
                build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
                requirement,
                requirement,
                build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
                call.into(),
                TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
                None,
                None,
            )
            .unwrap();
            grant.check(&leaf, "LinuxVirtualMemoryIo").unwrap();
        }
        let mprotect_call = SyscallTerminalMechanismIdentity::new(
            target,
            rejected_number,
            CheckedSyscallArgumentContractIdentity::from_digest([9; 32]),
        );
        let mprotect_leaf = TerminalAuthorityClosureLeaf::new(
            build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
            requirement,
            requirement,
            build_providers::plans::ProviderPlanDigest::from_digest([2; 32]),
            mprotect_call.into(),
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            None,
            None,
        )
        .unwrap();
        assert!(grant.check(&mprotect_leaf, "LinuxVirtualMemoryIo").is_err());
    }
}
