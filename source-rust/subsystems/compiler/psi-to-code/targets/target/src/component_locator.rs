// Normalizes separately published component image locators and joins them with foreign locators in `NormalizedImportLocator`.

use crate::{NormalizedForeignLocator, TargetProfile};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedComponentLocator {
    target: TargetProfile,  // Admitted hosted ELF, Mach-O, or Windows PE profile.
    image_digest: [u8; 32], // Non-zero digest of the target-bound shared component image.
    slot_commitment: [u8; 32], // Non-zero export-slot digest from `component_export_slot`.
    identity_digest: [u8; 32], // Domain-separated digest sealing target, image, and slot.
}

impl NormalizedComponentLocator {
    pub fn new(
        target: TargetProfile,
        image_digest: [u8; 32],
        slot_commitment: [u8; 32],
    ) -> Result<Self, &'static str> {
        if !matches!(
            target,
            TargetProfile::LinuxX64
                | TargetProfile::LinuxArm64
                | TargetProfile::MacosX64
                | TargetProfile::MacosArm64
                | TargetProfile::IosArm64
                | TargetProfile::IosArm64Simulator
                | TargetProfile::WindowsX64
                | TargetProfile::WindowsArm64
        ) {
            return Err("component linkage requires an admitted ELF, Mach-O, or Windows PE target");
        }
        if image_digest == [0; 32] || slot_commitment == [0; 32] {
            return Err("component linkage requires exact image and export-slot commitments");
        }
        let mut digest =
            crate::digest_encoder::DomainDigestEncoder::new(b"omega.component-import-locator.v1");
        digest.bytes(target.target_name().as_bytes());
        digest.raw(&image_digest);
        digest.raw(&slot_commitment);
        Ok(Self {
            target,
            image_digest,
            slot_commitment,
            identity_digest: digest.finish(),
        })
    }

    pub fn for_image(
        target: TargetProfile,
        contents: &[u8],
        slot: [u8; 32],
    ) -> Result<Self, &'static str> {
        let mut digest =
            crate::digest_encoder::DomainDigestEncoder::new(b"omega.component-shared-image.v1");
        digest.bytes(target.target_name().as_bytes());
        digest.bytes(contents);
        Self::new(target, digest.finish(), slot)
    }

    pub const fn target(&self) -> TargetProfile {
        self.target
    }
    pub const fn image_digest(&self) -> &[u8; 32] {
        &self.image_digest
    }
    pub const fn slot_commitment(&self) -> &[u8; 32] {
        &self.slot_commitment
    }
    pub const fn identity_digest(&self) -> &[u8; 32] {
        &self.identity_digest
    }

    pub fn image_filename(&self) -> String {
        let extension = match self.target.native_target().object_format {
            crate::ObjectFormat::Elf => "so",
            crate::ObjectFormat::MachO => "dylib",
            crate::ObjectFormat::Coff => "dll",
            crate::ObjectFormat::WasmModule | crate::ObjectFormat::WasmComponent => "wasm",
            crate::ObjectFormat::AlphaTape => "alpha",
        };
        const PREFIX: &str = "libomega-component-";
        let mut filename = String::with_capacity(PREFIX.len() + 64 + 1 + extension.len());
        filename.push_str(PREFIX);
        push_hexadecimal(&mut filename, &self.image_digest);
        filename.push('.');
        filename.push_str(extension);
        filename
    }
    pub fn export_symbol(&self) -> String {
        const PREFIX: &str = "__omega_slot_";
        let mut symbol_name = String::with_capacity(PREFIX.len() + 64);
        symbol_name.push_str(PREFIX);
        push_hexadecimal(&mut symbol_name, &self.slot_commitment);
        symbol_name
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormalizedImportLocator {
    Foreign(NormalizedForeignLocator),
    Component(NormalizedComponentLocator),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImportLocatorIdentityDigest([u8; 32]);
impl ImportLocatorIdentityDigest {
    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormalizedImportLocatorRef<'locator> {
    Foreign(&'locator NormalizedForeignLocator),
    Component(&'locator NormalizedComponentLocator),
}

impl NormalizedImportLocatorRef<'_> {
    pub fn to_owned(self) -> NormalizedImportLocator {
        match self {
            Self::Foreign(locator) => NormalizedImportLocator::Foreign(locator.clone()),
            Self::Component(locator) => NormalizedImportLocator::Component(locator.clone()),
        }
    }
    pub const fn target(self) -> TargetProfile {
        match self {
            Self::Foreign(locator) => locator.target(),
            Self::Component(locator) => locator.target(),
        }
    }
    pub fn identity_digest(self) -> ImportLocatorIdentityDigest {
        match self {
            Self::Foreign(locator) => {
                ImportLocatorIdentityDigest(locator.identity_digest().as_bytes())
            }
            Self::Component(locator) => ImportLocatorIdentityDigest(*locator.identity_digest()),
        }
    }
}

impl From<NormalizedForeignLocator> for NormalizedImportLocator {
    fn from(locator: NormalizedForeignLocator) -> Self {
        Self::Foreign(locator)
    }
}

impl From<NormalizedComponentLocator> for NormalizedImportLocator {
    fn from(locator: NormalizedComponentLocator) -> Self {
        Self::Component(locator)
    }
}

impl NormalizedImportLocator {
    pub const fn as_ref(&self) -> NormalizedImportLocatorRef<'_> {
        match self {
            Self::Foreign(locator) => NormalizedImportLocatorRef::Foreign(locator),
            Self::Component(locator) => NormalizedImportLocatorRef::Component(locator),
        }
    }
    pub const fn target(&self) -> TargetProfile {
        match self {
            Self::Foreign(locator) => locator.target(),
            Self::Component(locator) => locator.target(),
        }
    }
    pub fn identity_digest(&self) -> ImportLocatorIdentityDigest {
        match self {
            Self::Foreign(locator) => {
                ImportLocatorIdentityDigest(locator.identity_digest().as_bytes())
            }
            Self::Component(locator) => ImportLocatorIdentityDigest(*locator.identity_digest()),
        }
    }
}

pub fn component_export_slot(
    vocabulary: u16,
    semantic_subject: &[u8; 32],
    calling_application: &[u8; 32],
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(b"omega.component-export-slot.v1");
    digest.raw(&vocabulary.to_le_bytes());
    digest.raw(semantic_subject);
    digest.raw(calling_application);
    digest.finish()
}

impl std::fmt::LowerHex for ImportLocatorIdentityDigest {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let bytes = hexadecimal_bytes(&self.0);
        formatter.write_str(std::str::from_utf8(&bytes).expect("ASCII digest"))
    }
}

impl std::fmt::LowerHex for crate::ForeignLocatorIdentityDigest {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        ImportLocatorIdentityDigest(self.as_bytes()).fmt(formatter)
    }
}

fn push_hexadecimal(output: &mut String, bytes: &[u8; 32]) {
    let encoded = hexadecimal_bytes(bytes);
    output.push_str(std::str::from_utf8(&encoded).expect("ASCII digest"));
}

fn hexadecimal_bytes(bytes: &[u8; 32]) -> [u8; 64] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut hexadecimal_bytes = [0u8; 64];
    for (digest_byte_index, &byte) in bytes.iter().enumerate() {
        hexadecimal_bytes[digest_byte_index * 2] = HEX[(byte >> 4) as usize];
        hexadecimal_bytes[digest_byte_index * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    hexadecimal_bytes
}

#[cfg(test)]
mod tests {
    use super::NormalizedComponentLocator;
    use crate::TargetProfile;

    #[test]
    fn windows_component_locator_names_a_pe_sibling() {
        let locators = [TargetProfile::WindowsX64, TargetProfile::WindowsArm64].map(|target| {
            let locator =
                NormalizedComponentLocator::for_image(target, b"component bytes", [7; 32])
                    .expect("both Windows targets admit component DLLs");
            assert!(locator.image_filename().starts_with("libomega-component-"));
            assert!(locator.image_filename().ends_with(".dll"));
            assert!(locator.export_symbol().starts_with("__omega_slot_"));
            locator
        });
        assert_ne!(locators[0].identity_digest(), locators[1].identity_digest());
        assert!(
            NormalizedComponentLocator::for_image(
                TargetProfile::UefiX64,
                b"component bytes",
                [7; 32]
            )
            .is_err()
        );
    }
}
