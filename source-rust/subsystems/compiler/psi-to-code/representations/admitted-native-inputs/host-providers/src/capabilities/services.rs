//! Reviewed service cohorts and target-specific import capabilities.
use build_providers::plans::{ServiceMethod, ServiceSchema};
use semantic_vocabulary::PortableFilesystemAuthorityFacet;

const DARWIN_CLOCK_TRAIT: &str = "DarwinClock";
const LIBSYSTEM_INSTALL_NAME: &[u8] = b"/usr/lib/libSystem.B.dylib";

pub fn permitted_filesystem_facets(
    name: &str,
) -> Option<&'static [PortableFilesystemAuthorityFacet]> {
    use PortableFilesystemAuthorityFacet as Facet;
    const ALL: &[Facet] = &Facet::ALL;
    const CONTENT_READ: &[Facet] = &[Facet::ContentRead];
    const CONTENT_WRITE: &[Facet] = &[Facet::ContentWrite];
    const METADATA_QUERY: &[Facet] = &[Facet::MetadataQuery];
    const DIRECTORY_ENUMERATION: &[Facet] = &[Facet::DirectoryEnumeration];
    const NAMESPACE_MUTATION: &[Facet] = &[Facet::NamespaceMutation];
    const METADATA_MUTATION: &[Facet] = &[Facet::MetadataMutation];
    const CREATE: &[Facet] = &[
        Facet::ContentWrite,
        Facet::NamespaceMutation,
        Facet::MetadataMutation,
    ];
    const CREATE_DIR: &[Facet] = &[Facet::NamespaceMutation, Facet::MetadataMutation];
    const EMPTY: &[Facet] = &[];
    Some(match name {
        "create" => CREATE,
        "open" | "open_create" | "open_at" | "open_path_handle" => ALL,
        "read" | "read_at" => CONTENT_READ,
        "write" | "write_at" | "set_len" => CONTENT_WRITE,
        "remove" | "remove_dir" | "unlink_at" | "rename" | "hard_link" | "symlink"
        | "create_hard_link" | "remove_name" | "remove_dir_name" => NAMESPACE_MUTATION,
        "create_dir" | "create_dir_name" => CREATE_DIR,
        "set_permissions"
        | "set_file_permissions"
        | "set_file_time"
        | "set_file_times"
        | "change_owner"
        | "change_owner_no_follow"
        | "change_file_owner" => METADATA_MUTATION,
        "canonicalize"
        | "read_metadata"
        | "read_file_metadata"
        | "read_symlink_metadata"
        | "final_path_name_by_handle"
        | "read_link" => METADATA_QUERY,
        "read_dir" | "find_first" | "find_next" => DIRECTORY_ENUMERATION,
        "sync" | "sync_data" | "lock_file" | "lock_file_ex" | "unlock_file" | "seek"
        | "get_osfhandle" | "duplicate" | "get_last_error" | "errno" => EMPTY,
        "close" | "find_close" | "close_handle" => EMPTY,
        _ => return None,
    })
}

pub fn settled_time_host_cohort(name: &str) -> bool {
    matches!(
        name,
        "monotonic_ticks"
            | "monotonic_ticks_per_second"
            | "wall_clock_raw"
            | "wall_clock_units_per_second"
            | "wall_clock_epoch_offset_seconds"
            | "sleep"
    )
}

#[derive(Clone, Copy)]
pub enum ReviewedDarwinClockSymbol {
    ClockGettimeNsecNp,
    MachAbsoluteTime,
}

impl ReviewedDarwinClockSymbol {
    const fn symbol_bytes(self) -> &'static [u8] {
        match self {
            Self::ClockGettimeNsecNp => b"_clock_gettime_nsec_np",
            Self::MachAbsoluteTime => b"_mach_absolute_time",
        }
    }
}

pub fn reviewed_darwin_clock_symbol(
    schema: &ServiceSchema,
    method: &ServiceMethod,
) -> Option<ReviewedDarwinClockSymbol> {
    if schema.identity_text(schema.declaration.trait_name) != DARWIN_CLOCK_TRAIT
        || method.requirement_owner != schema.identity_text(schema.declaration.trait_name)
    {
        return None;
    }
    match method.name.as_str() {
        "clock_ns" => Some(ReviewedDarwinClockSymbol::ClockGettimeNsecNp),
        "mach_absolute_time" => Some(ReviewedDarwinClockSymbol::MachAbsoluteTime),
        _ => None,
    }
}

pub fn darwin_libsystem_locator(
    target: target::TargetProfile,
    symbol: &[u8],
) -> Option<target::ForeignLocatorIdentityDigest> {
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::MachODylibSymbol {
            install_name: LIBSYSTEM_INSTALL_NAME.to_vec(),
            symbol: symbol.to_vec(),
        },
        target,
    )
    .ok()?;
    Some(locator.identity_digest())
}

// Cache the four (macOS arch x Darwin clock symbol) normalized locators once
// so per-boundary classification avoids re-allocating and re-hashing the same
// libSystem dylib descriptors.
pub fn cached_darwin_clock_locator(
    target: target::TargetProfile,
    symbol: ReviewedDarwinClockSymbol,
) -> Option<target::ForeignLocatorIdentityDigest> {
    use std::sync::OnceLock;
    static LOCATORS: OnceLock<[Option<target::ForeignLocatorIdentityDigest>; 4]> = OnceLock::new();
    let table = LOCATORS.get_or_init(|| {
        [
            darwin_libsystem_locator(
                target::TargetProfile::MacosArm64,
                ReviewedDarwinClockSymbol::ClockGettimeNsecNp.symbol_bytes(),
            ),
            darwin_libsystem_locator(
                target::TargetProfile::MacosArm64,
                ReviewedDarwinClockSymbol::MachAbsoluteTime.symbol_bytes(),
            ),
            darwin_libsystem_locator(
                target::TargetProfile::MacosX64,
                ReviewedDarwinClockSymbol::ClockGettimeNsecNp.symbol_bytes(),
            ),
            darwin_libsystem_locator(
                target::TargetProfile::MacosX64,
                ReviewedDarwinClockSymbol::MachAbsoluteTime.symbol_bytes(),
            ),
        ]
    });
    let index = match (target, symbol) {
        (target::TargetProfile::MacosArm64, ReviewedDarwinClockSymbol::ClockGettimeNsecNp) => 0,
        (target::TargetProfile::MacosArm64, ReviewedDarwinClockSymbol::MachAbsoluteTime) => 1,
        (target::TargetProfile::MacosX64, ReviewedDarwinClockSymbol::ClockGettimeNsecNp) => 2,
        (target::TargetProfile::MacosX64, ReviewedDarwinClockSymbol::MachAbsoluteTime) => 3,
        _ => return None,
    };
    table[index]
}

#[derive(Clone, Copy)]
pub enum PosixOperation {
    DescriptorFreePoll,
    OpenInternetDatagram { darwin: bool },
}

impl PosixOperation {
    pub fn lookup(
        profile: target::TargetProfile,
        identity: target::ForeignLocatorIdentityDigest,
    ) -> Option<Self> {
        use target::TargetProfile::{LinuxArm64, LinuxX64, MacosArm64, MacosX64};

        type Reviewed = (
            target::TargetProfile,
            target::ForeignLocatorIdentityDigest,
            PosixOperation,
        );
        static LOCATORS: std::sync::OnceLock<[Reviewed; 6]> = std::sync::OnceLock::new();
        LOCATORS
            .get_or_init(|| {
                let darwin = |target, symbol, contract| {
                    (
                        target,
                        darwin_libsystem_locator(target, symbol)
                            .expect("reviewed libSystem export"),
                        contract,
                    )
                };
                let linux = |target, version: &[u8]| {
                    let locator = target::normalize_foreign_locator(
                        target::ForeignLocatorCandidate::ElfVersioned {
                            object: b"libc.so.6".to_vec(),
                            symbol: b"socket".to_vec(),
                            version: version.to_vec(),
                        },
                        target,
                    )
                    .expect("reviewed glibc socket export");
                    (
                        target,
                        locator.identity_digest(),
                        Self::OpenInternetDatagram { darwin: false },
                    )
                };
                [
                    darwin(MacosArm64, b"_poll", Self::DescriptorFreePoll),
                    darwin(MacosX64, b"_poll", Self::DescriptorFreePoll),
                    darwin(
                        MacosArm64,
                        b"_socket",
                        Self::OpenInternetDatagram { darwin: true },
                    ),
                    darwin(
                        MacosX64,
                        b"_socket",
                        Self::OpenInternetDatagram { darwin: true },
                    ),
                    linux(LinuxX64, b"GLIBC_2.2.5"),
                    linux(LinuxArm64, b"GLIBC_2.17"),
                ]
            })
            .iter()
            .find(|(target, locator, _)| *target == profile && *locator == identity)
            .map(|(_, _, contract)| *contract)
    }
}
