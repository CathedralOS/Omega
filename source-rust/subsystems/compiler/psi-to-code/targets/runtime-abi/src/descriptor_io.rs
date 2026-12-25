// Recognizes exact native descriptor I/O entry identities (`DescriptorAbi`,
// `DescriptorOperation`) by normalized locator digest or Linux syscall number.

use std::sync::OnceLock;
use target::{
    ForeignLocatorCandidate, ForeignLocatorIdentityDigest, NormalizedForeignLocator, TargetProfile,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorOperation {
    Read,
    Write,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorAbi {
    WindowsCrt,
    DarwinLibSystem,
    LinuxLibc,
    LinuxKernel,
}

pub fn descriptor_import(
    locator: &NormalizedForeignLocator,
) -> Option<(DescriptorAbi, DescriptorOperation)> {
    // The modeled adapter separately requires the operation's finite input
    // or buffered output capability. Recognition supplies no environment or
    // permission to execute the same locator through an unmodeled worker.
    descriptor_import_identity(locator)
}

pub fn descriptor_import_identity(
    locator: &NormalizedForeignLocator,
) -> Option<(DescriptorAbi, DescriptorOperation)> {
    descriptor_import_by_digest(locator.target(), locator.identity_digest())
}

struct CachedDescriptorDigests {
    macos_arm64: [ForeignLocatorIdentityDigest; 2],
    macos_x64: [ForeignLocatorIdentityDigest; 2],
    ios_arm64: [ForeignLocatorIdentityDigest; 2],
    ios_arm64_simulator: [ForeignLocatorIdentityDigest; 2],
    windows_x64: [ForeignLocatorIdentityDigest; 2],
    windows_arm64: [ForeignLocatorIdentityDigest; 2],
    linux_x64: [ForeignLocatorIdentityDigest; 2],
    linux_arm64: [ForeignLocatorIdentityDigest; 2],
    windows_x64_setmode: ForeignLocatorIdentityDigest,
    windows_arm64_setmode: ForeignLocatorIdentityDigest,
}

fn normalized_digest(
    candidate: ForeignLocatorCandidate,
    target: TargetProfile,
) -> ForeignLocatorIdentityDigest {
    target::normalize_foreign_locator(candidate, target)
        .expect("canonical runtime descriptor locator must normalize")
        .identity_digest()
}

fn cached_descriptor_digests() -> &'static CachedDescriptorDigests {
    static DIGESTS: OnceLock<CachedDescriptorDigests> = OnceLock::new();
    DIGESTS.get_or_init(|| {
        let darwin_pair = |target| {
            [
                normalized_digest(
                    ForeignLocatorCandidate::MachODylibSymbol {
                        install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                        symbol: b"_read".to_vec(),
                    },
                    target,
                ),
                normalized_digest(
                    ForeignLocatorCandidate::MachODylibSymbol {
                        install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                        symbol: b"_write".to_vec(),
                    },
                    target,
                ),
            ]
        };
        let windows_pair = |target| {
            [
                normalized_digest(
                    ForeignLocatorCandidate::PeByName {
                        library: b"msvcrt.dll".to_vec(),
                        export: b"_read".to_vec(),
                    },
                    target,
                ),
                normalized_digest(
                    ForeignLocatorCandidate::PeByName {
                        library: b"msvcrt.dll".to_vec(),
                        export: b"_write".to_vec(),
                    },
                    target,
                ),
            ]
        };
        let linux_pair = |target, version: &[u8]| {
            [
                normalized_digest(
                    ForeignLocatorCandidate::ElfVersioned {
                        object: b"libc.so.6".to_vec(),
                        symbol: b"read".to_vec(),
                        version: version.to_vec(),
                    },
                    target,
                ),
                normalized_digest(
                    ForeignLocatorCandidate::ElfVersioned {
                        object: b"libc.so.6".to_vec(),
                        symbol: b"write".to_vec(),
                        version: version.to_vec(),
                    },
                    target,
                ),
            ]
        };
        let windows_setmode = |target| {
            normalized_digest(
                ForeignLocatorCandidate::PeByName {
                    library: b"msvcrt.dll".to_vec(),
                    export: b"_setmode".to_vec(),
                },
                target,
            )
        };
        CachedDescriptorDigests {
            macos_arm64: darwin_pair(TargetProfile::MacosArm64),
            macos_x64: darwin_pair(TargetProfile::MacosX64),
            ios_arm64: darwin_pair(TargetProfile::IosArm64),
            ios_arm64_simulator: darwin_pair(TargetProfile::IosArm64Simulator),
            windows_x64: windows_pair(TargetProfile::WindowsX64),
            windows_arm64: windows_pair(TargetProfile::WindowsArm64),
            // Pin each Linux architecture to its baseline glibc symbol version so
            // lookalike or mismatched symbol versions are never accepted.
            linux_x64: linux_pair(TargetProfile::LinuxX64, b"GLIBC_2.2.5"),
            linux_arm64: linux_pair(TargetProfile::LinuxArm64, b"GLIBC_2.17"),
            windows_x64_setmode: windows_setmode(TargetProfile::WindowsX64),
            windows_arm64_setmode: windows_setmode(TargetProfile::WindowsArm64),
        }
    })
}

pub fn descriptor_import_by_digest(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<(DescriptorAbi, DescriptorOperation)> {
    let (abi, [read, write]) = match target {
        TargetProfile::MacosArm64 => (
            DescriptorAbi::DarwinLibSystem,
            cached_descriptor_digests().macos_arm64,
        ),
        TargetProfile::MacosX64 => (
            DescriptorAbi::DarwinLibSystem,
            cached_descriptor_digests().macos_x64,
        ),
        TargetProfile::IosArm64 => (
            DescriptorAbi::DarwinLibSystem,
            cached_descriptor_digests().ios_arm64,
        ),
        TargetProfile::IosArm64Simulator => (
            DescriptorAbi::DarwinLibSystem,
            cached_descriptor_digests().ios_arm64_simulator,
        ),
        TargetProfile::WindowsX64 => (
            DescriptorAbi::WindowsCrt,
            cached_descriptor_digests().windows_x64,
        ),
        TargetProfile::WindowsArm64 => (
            DescriptorAbi::WindowsCrt,
            cached_descriptor_digests().windows_arm64,
        ),
        TargetProfile::LinuxX64 => (
            DescriptorAbi::LinuxLibc,
            cached_descriptor_digests().linux_x64,
        ),
        TargetProfile::LinuxArm64 => (
            DescriptorAbi::LinuxLibc,
            cached_descriptor_digests().linux_arm64,
        ),
        TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => return None,
    };
    if locator == read {
        Some((abi, DescriptorOperation::Read))
    } else if locator == write {
        Some((abi, DescriptorOperation::Write))
    } else {
        None
    }
}

pub fn descriptor_mode_import(locator: &NormalizedForeignLocator) -> bool {
    descriptor_mode_import_by_digest(locator.target(), locator.identity_digest())
}

pub fn descriptor_mode_import_by_digest(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> bool {
    match target {
        TargetProfile::WindowsX64 => locator == cached_descriptor_digests().windows_x64_setmode,
        TargetProfile::WindowsArm64 => locator == cached_descriptor_digests().windows_arm64_setmode,
        TargetProfile::LinuxArm64
        | TargetProfile::LinuxX64
        | TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => false,
    }
}

pub const fn descriptor_system_call(
    target: TargetProfile,
    number: i64,
) -> Option<(DescriptorAbi, DescriptorOperation)> {
    // Linux x86-64 uses legacy syscall numbers (0/1), whereas asm-generic Linux
    // ABIs (arm64, riscv64) use 63/64.
    let operation = match (target, number) {
        (TargetProfile::LinuxX64, 0)
        | (TargetProfile::LinuxArm64 | TargetProfile::LinuxRiscv64, 63) => {
            DescriptorOperation::Read
        }
        (TargetProfile::LinuxX64, 1)
        | (TargetProfile::LinuxArm64 | TargetProfile::LinuxRiscv64, 64) => {
            DescriptorOperation::Write
        }
        _ => return None,
    };
    Some((DescriptorAbi::LinuxKernel, operation))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn libc(
        target: TargetProfile,
        object: &[u8],
        symbol: &[u8],
        version: &[u8],
    ) -> NormalizedForeignLocator {
        target::normalize_foreign_locator(
            ForeignLocatorCandidate::ElfVersioned {
                object: object.to_vec(),
                symbol: symbol.to_vec(),
                version: version.to_vec(),
            },
            target,
        )
        .unwrap()
    }

    #[test]
    fn libc_write_keeps_the_selected_version_and_syscall_contract_distinct() {
        for (target, version, number) in [
            (TargetProfile::LinuxX64, b"GLIBC_2.2.5".as_slice(), 1),
            (TargetProfile::LinuxArm64, b"GLIBC_2.17".as_slice(), 64),
        ] {
            assert_eq!(
                descriptor_import(&libc(target, b"libc.so.6", b"write", version)),
                Some((DescriptorAbi::LinuxLibc, DescriptorOperation::Write))
            );
            assert_eq!(
                descriptor_system_call(target, number),
                Some((DescriptorAbi::LinuxKernel, DescriptorOperation::Write))
            );
            assert_eq!(
                descriptor_import(&libc(target, b"libc.so.6", b"read", version)),
                Some((DescriptorAbi::LinuxLibc, DescriptorOperation::Read))
            );
            assert_eq!(
                descriptor_import_identity(&libc(target, b"libc.so.6", b"read", version)),
                Some((DescriptorAbi::LinuxLibc, DescriptorOperation::Read))
            );
        }
    }

    #[test]
    fn a_lookalike_export_or_other_libc_version_is_not_an_offer() {
        assert_eq!(
            descriptor_import(&libc(
                TargetProfile::LinuxX64,
                b"libc.so.6",
                b"read",
                b"GLIBC_2.17"
            )),
            None
        );
        for (object, symbol, version) in [
            (
                b"other.so.6".as_slice(),
                b"write".as_slice(),
                b"GLIBC_2.2.5".as_slice(),
            ),
            (
                b"libc.so.6".as_slice(),
                b"_write".as_slice(),
                b"GLIBC_2.2.5".as_slice(),
            ),
            (
                b"libc.so.6".as_slice(),
                b"write".as_slice(),
                b"GLIBC_2.17".as_slice(),
            ),
        ] {
            assert_eq!(
                descriptor_import(&libc(TargetProfile::LinuxX64, object, symbol, version)),
                None
            );
            assert_eq!(
                descriptor_import_identity(&libc(TargetProfile::LinuxX64, object, symbol, version)),
                None
            );
        }
    }

    #[test]
    fn darwin_and_windows_descriptor_imports_and_setmode_match_cached_digests() {
        for target in [TargetProfile::MacosArm64, TargetProfile::MacosX64] {
            for (symbol, operation) in [
                (b"_read".as_slice(), DescriptorOperation::Read),
                (b"_write".as_slice(), DescriptorOperation::Write),
            ] {
                let loc = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::MachODylibSymbol {
                        install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                        symbol: symbol.to_vec(),
                    },
                    target,
                )
                .unwrap();
                assert_eq!(
                    descriptor_import(&loc),
                    Some((DescriptorAbi::DarwinLibSystem, operation))
                );
                assert!(!descriptor_mode_import(&loc));
            }
        }
        for target in [TargetProfile::WindowsX64, TargetProfile::WindowsArm64] {
            for (export, operation) in [
                (b"_read".as_slice(), DescriptorOperation::Read),
                (b"_write".as_slice(), DescriptorOperation::Write),
            ] {
                let loc = target::normalize_foreign_locator(
                    ForeignLocatorCandidate::PeByName {
                        library: b"msvcrt.dll".to_vec(),
                        export: export.to_vec(),
                    },
                    target,
                )
                .unwrap();
                assert_eq!(
                    descriptor_import(&loc),
                    Some((DescriptorAbi::WindowsCrt, operation))
                );
                assert!(!descriptor_mode_import(&loc));
            }
            let setmode = target::normalize_foreign_locator(
                ForeignLocatorCandidate::PeByName {
                    library: b"msvcrt.dll".to_vec(),
                    export: b"_setmode".to_vec(),
                },
                target,
            )
            .unwrap();
            assert!(descriptor_mode_import(&setmode));
            assert_eq!(descriptor_import(&setmode), None);
        }
    }

    #[test]
    fn linux_riscv64_uses_generic_linux_read_and_write_syscalls() {
        assert_eq!(
            descriptor_system_call(TargetProfile::LinuxRiscv64, 63),
            Some((DescriptorAbi::LinuxKernel, DescriptorOperation::Read))
        );
        assert_eq!(
            descriptor_system_call(TargetProfile::LinuxRiscv64, 64),
            Some((DescriptorAbi::LinuxKernel, DescriptorOperation::Write))
        );
        assert_eq!(descriptor_system_call(TargetProfile::LinuxRiscv64, 0), None);
        assert_eq!(descriptor_system_call(TargetProfile::LinuxRiscv64, 1), None);
        assert_eq!(
            descriptor_import_by_digest(
                TargetProfile::LinuxRiscv64,
                ForeignLocatorIdentityDigest::from_digest([0; 32]),
            ),
            None
        );
        assert!(!descriptor_mode_import_by_digest(
            TargetProfile::LinuxRiscv64,
            ForeignLocatorIdentityDigest::from_digest([0; 32]),
        ));
    }
}
