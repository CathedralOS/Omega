//! File handle lifetime effects for normalized imports with a checked plan.
use std::sync::OnceLock;
use target::{ForeignLocatorIdentityDigest, TargetProfile};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileHandleEffect {
    Acquire,
    Preserve,
    Release,
}

pub(super) fn effect(
    target: TargetProfile,
    locator: ForeignLocatorIdentityDigest,
) -> Option<FileHandleEffect> {
    static ROWS: OnceLock<
        Vec<(
            TargetProfile,
            ForeignLocatorIdentityDigest,
            FileHandleEffect,
        )>,
    > = OnceLock::new();
    let rows = ROWS.get_or_init(|| {
        let mut rows = Vec::new();
        for profile in [TargetProfile::MacosArm64, TargetProfile::MacosX64] {
            rows.extend(
                darwin_open_locators(profile)
                    .into_iter()
                    .map(|entry| (profile, entry, FileHandleEffect::Acquire)),
            );
            rows.extend(
                darwin_preserving_locators(profile)
                    .into_iter()
                    .map(|entry| (profile, entry, FileHandleEffect::Preserve)),
            );
            rows.push((
                profile,
                darwin_locator(profile, b"_close").expect("Darwin close import"),
                FileHandleEffect::Release,
            ));
        }
        for profile in TargetProfile::ALL
            .into_iter()
            .filter(|profile| profile.imports_through_pe())
        {
            rows.extend(
                windows_preserving_locators(profile)
                    .into_iter()
                    .map(|entry| (profile, entry, FileHandleEffect::Preserve)),
            );
            rows.push((
                profile,
                pe_locator(profile, b"kernel32.dll", b"CreateFileW")
                    .expect("Windows file acquisition"),
                FileHandleEffect::Acquire,
            ));
            rows.push((
                profile,
                pe_locator(profile, b"kernel32.dll", b"CloseHandle")
                    .expect("Windows handle release"),
                FileHandleEffect::Release,
            ));
        }
        rows.sort_unstable_by_key(|row| (row.0 as u8, row.1));
        rows
    });
    let index = rows
        .binary_search_by_key(&(target as u8, locator), |row| (row.0 as u8, row.1))
        .ok()?;
    Some(rows[index].2)
}

fn darwin_locator(target: TargetProfile, symbol: &[u8]) -> Option<ForeignLocatorIdentityDigest> {
    target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::MachODylibSymbol {
            install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
            symbol: symbol.to_vec(),
        },
        target,
    )
    .ok()
    .map(|locator| locator.identity_digest())
}
fn pe_locator(
    target: TargetProfile,
    library: &[u8],
    export: &[u8],
) -> Option<target::ForeignLocatorIdentityDigest> {
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: library.to_vec(),
            export: export.to_vec(),
        },
        target,
    )
    .ok()?;
    Some(locator.identity_digest())
}

fn darwin_locators(
    target: TargetProfile,
    symbols: &[&[u8]],
) -> Vec<target::ForeignLocatorIdentityDigest> {
    symbols
        .iter()
        .filter_map(|sym| darwin_locator(target, sym))
        .collect()
}

fn darwin_open_locators(target: TargetProfile) -> Vec<target::ForeignLocatorIdentityDigest> {
    darwin_locators(target, &[b"_open", b"___open", b"_openat"])
}

fn darwin_preserving_locators(target: TargetProfile) -> Vec<target::ForeignLocatorIdentityDigest> {
    darwin_locators(
        target,
        &[
            b"_fstat",
            b"_fstat$INODE64",
            b"_lseek",
            b"_fsync",
            b"_fdatasync",
            b"_flock",
            b"_fchmod",
            b"_fchown",
            b"_ftruncate",
            b"___getdirentries64",
            b"_pread",
            b"_pwrite",
            b"_read",
            b"_write",
        ],
    )
}

fn windows_preserving_locators(target: TargetProfile) -> Vec<target::ForeignLocatorIdentityDigest> {
    let entries: &[(&[u8], &[u8])] = &[
        (b"kernel32.dll", b"GetFinalPathNameByHandleW"),
        (b"kernel32.dll", b"ReadFile"),
        (b"kernel32.dll", b"WriteFile"),
        (b"kernel32.dll", b"FlushFileBuffers"),
        (b"kernel32.dll", b"SetFilePointerEx"),
        (b"kernel32.dll", b"GetFileTime"),
        (b"kernel32.dll", b"SetFileTime"),
        (b"kernel32.dll", b"GetFileSizeEx"),
        (b"kernel32.dll", b"GetFileInformationByHandle"),
        (b"ntdll.dll", b"NtQueryInformationFile"),
    ];
    entries
        .iter()
        .filter_map(|(dll, exp)| pe_locator(target, dll, exp))
        .collect()
}
