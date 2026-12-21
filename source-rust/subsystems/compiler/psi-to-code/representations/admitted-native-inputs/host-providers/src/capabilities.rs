//! Host capabilities are indexed by the normalized target and locator identity.
//! Policy owners still check the calling contract and the runner's actual grants.
use semantic_vocabulary::TerminalAuthorityClass as Class;
use target::{ForeignLocatorIdentityDigest, TargetProfile};
mod confined;
pub use confined::class_mask;
mod handles;
mod reviewed;
pub mod services;
pub use handles::FileHandleEffect;

#[derive(Clone, Copy)]
pub struct HostImport {
    reviewed: Option<&'static [Class]>,
    handle: Option<FileHandleEffect>,
    confined: Option<&'static confined::ScopedForeignEntry>,
}

impl HostImport {
    /// Missing metadata leaves that use unclassified, including on a different target.
    pub fn new(target: TargetProfile, locator: ForeignLocatorIdentityDigest) -> Self {
        Self {
            reviewed: reviewed::classes(target, locator),
            handle: handles::effect(target, locator),
            confined: confined::classes(target, locator),
        }
    }
    pub fn reviewed_classes(self) -> Option<&'static [Class]> {
        self.reviewed
    }
    pub fn file_handle_effect(self) -> Option<FileHandleEffect> {
        self.handle
    }
    pub fn confined_classes(self, private_filesystem: bool) -> Option<u16> {
        self.confined
            .filter(|entry| !entry.requires_private_fs || private_filesystem)
            .map(|entry| entry.mask)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_write_requires_the_exact_import_and_confinement() {
        let profile = TargetProfile::WindowsX64;
        let digest = |library: &[u8]| {
            target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::PeByName {
                    library: library.to_vec(),
                    export: b"WriteFile".to_vec(),
                },
                profile,
            )
            .unwrap()
            .identity_digest()
        };
        let write = digest(b"kernel32.dll");
        let capability = HostImport::new(profile, write);
        assert_eq!(
            capability.file_handle_effect(),
            Some(FileHandleEffect::Preserve)
        );
        assert_eq!(capability.confined_classes(false), None);
        assert_eq!(
            capability.confined_classes(true),
            Some(class_mask(&[Class::FilesystemContentWrite]))
        );
        assert!(
            capability
                .reviewed_classes()
                .unwrap()
                .contains(&Class::ProcessOutput)
        );
        for other in [
            HostImport::new(TargetProfile::LinuxX64, write),
            HostImport::new(profile, digest(b"unrelated.dll")),
        ] {
            assert_eq!(other.file_handle_effect(), None);
            assert_eq!(other.confined_classes(true), None);
            assert_eq!(other.reviewed_classes(), None);
        }
    }
}
