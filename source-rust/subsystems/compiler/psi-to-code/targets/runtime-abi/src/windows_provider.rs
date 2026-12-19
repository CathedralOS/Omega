// Detects whether a Windows x64 module's foreign imports require bundling the
// companion `omega_host.dll` Internet provider.
pub const WINDOWS_INTERNET_PROVIDER_LIBRARY: &[u8] = b"omega_host.dll";

pub fn needs_windows_internet_companion<'a>(
    imports: impl IntoIterator<Item = target::NormalizedImportLocatorRef<'a>>,
) -> bool {
    let mut requested = false;
    for import in imports {
        let target::NormalizedImportLocatorRef::Foreign(foreign) = import else {
            continue;
        };
        if foreign.target() != target::TargetProfile::WindowsX64 {
            continue;
        }
        let (library, exported) = match foreign.locator() {
            target::ForeignLocatorCandidate::PeByName { library, export } => (
                library,
                matches!(export.as_slice(), b"inet_lnaof" | b"inet_makeaddr"),
            ),
            target::ForeignLocatorCandidate::PeByOrdinal { library, ordinal } => {
                (library, matches!(ordinal, 1 | 2))
            }
            target::ForeignLocatorCandidate::ElfVersioned { .. }
            | target::ForeignLocatorCandidate::MachODylibSymbol { .. }
            | target::ForeignLocatorCandidate::WasmImport { .. } => continue,
        };
        if !library.eq_ignore_ascii_case(WINDOWS_INTERNET_PROVIDER_LIBRARY) {
            continue;
        }
        // Windows resolves every import of this filename to the same DLL at load
        // time, so an unknown export means the bundled companion cannot satisfy it.
        if !exported {
            return false;
        }
        // Require exact case for emission while still rejecting case-folded collisions above.
        requested |= library == WINDOWS_INTERNET_PROVIDER_LIBRARY;
    }
    requested
}
