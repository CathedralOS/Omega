// Represents executable and foreign shared-library image emission requests and reconciles them with application metadata.

use crate::{
    ApplicationIdentifier, HostedApplicationIntent, MachoPlatform, NativeTarget,
    NormalizedElfInterpreterPlan, ObjectFormat, TargetProfile,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignSharedLibraryDataRelocation {
    pub offset: u64,
    pub target_machine_id: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForeignSharedLibraryExportTarget {
    Unresolved,
    Function {
        machine_id: u64,
    },
    Data {
        bytes: Vec<u8>,
        align: u64,
        relocations: Vec<ForeignSharedLibraryDataRelocation>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignSharedLibraryExportRequest {
    pub declaration_path: String,
    pub target: ForeignSharedLibraryExportTarget,
    pub export_name: Vec<u8>,
    pub ordinal: Option<u16>,
    pub section: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignSharedLibraryRequest {
    pub library_name: Vec<u8>,
    pub file_name: String,
    pub exports: Vec<ForeignSharedLibraryExportRequest>,
}

/// Checked `Build::export_provider` operation lowered for WebAssembly export emission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmProviderExport {
    pub export_name: String,
    pub machine_id: u64,
}

/// Derives the canonical WebAssembly export name for a `Build::export_provider`
/// operation from its public owning package name (when present), closed
/// requirement application, and member name:
/// `<package>::<requirement_application>::<member>` or
/// `<requirement_application>::<member>`.
pub fn wasm_provider_export_name(
    package_name: Option<&str>,
    schema_application: &str,
    member_name: &str,
) -> Result<String, &'static str> {
    if schema_application.is_empty() || schema_application.contains('\0') {
        return Err(
            "WebAssembly provider export requirement application must be nonempty and NUL-free",
        );
    }
    if member_name.is_empty() || member_name.contains('\0') {
        return Err("WebAssembly provider export member name must be nonempty and NUL-free");
    }
    if let Some(package) = package_name {
        if package.is_empty() || package.contains('\0') {
            return Err("WebAssembly provider export package name must be nonempty and NUL-free");
        }
        let already_prefixed = schema_application
            .strip_prefix(package)
            .is_some_and(|rest| rest.starts_with("::"));
        if already_prefixed {
            Ok(format!("{schema_application}::{member_name}"))
        } else {
            Ok(format!("{package}::{schema_application}::{member_name}"))
        }
    } else {
        Ok(format!("{schema_application}::{member_name}"))
    }
}

/// Derives the deterministic native Mach-O, ELF, or PE export symbol name for
/// a `Build::export_provider` operation from its closed `TerminalModule`
/// schema declaration, schema application, and member name.
///
/// The 16-hex-char BLAKE3 suffix binds the exact `(schema_declaration,
/// schema_application, member_name)` tuple so distinct traits or packages with
/// matching member spellings never collide, and both emission and runtime
/// verification compute the exact symbol name from the verified `TerminalModule`
/// alone.
pub fn native_provider_export_symbol(
    profile: TargetProfile,
    schema_declaration: &str,
    schema_application: &str,
    member_name: &str,
) -> Result<Vec<u8>, &'static str> {
    if schema_declaration.is_empty() || schema_declaration.contains('\0') {
        return Err("native provider export schema declaration must be nonempty and NUL-free");
    }
    if schema_application.is_empty() || schema_application.contains('\0') {
        return Err("native provider export requirement application must be nonempty and NUL-free");
    }
    if member_name.is_empty() || member_name.contains('\0') {
        return Err("native provider export member name must be nonempty and NUL-free");
    }
    let prefix = match profile.native_target().object_format {
        ObjectFormat::MachO => "___omega_provider_",
        ObjectFormat::Elf | ObjectFormat::Coff => "__omega_provider_",
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
            return Err("native provider export symbol requires an ELF, Mach-O, or PE target");
        }
    };
    let mut encoder =
        crate::digest_encoder::DomainDigestEncoder::new(b"omega.native-provider-export.v1");
    encoder.bytes(schema_declaration.as_bytes());
    encoder.bytes(schema_application.as_bytes());
    encoder.bytes(member_name.as_bytes());
    let digest = encoder.finish();

    let mut symbol = String::with_capacity(prefix.len() + member_name.len() + 1 + 16);
    symbol.push_str(prefix);
    for byte in member_name.bytes() {
        if byte.is_ascii_alphanumeric() || byte == b'_' {
            symbol.push(byte as char);
        } else {
            symbol.push('_');
        }
    }
    symbol.push('_');
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for byte in &digest[..8] {
        symbol.push(HEX[(byte >> 4) as usize] as char);
        symbol.push(HEX[(byte & 0x0f) as usize] as char);
    }
    Ok(symbol.into_bytes())
}

#[derive(Debug, Clone)]
pub enum ExecutableImageEmissionRequest {
    Direct {
        subsystem: u16, // PE/COFF subsystem code; must match `NativeApplicationMetadata::subsystem`.
        code_signature_identifier: Option<String>, // Required for signed macOS GUI Mach-O images; filled from metadata if omitted.
    },
    DynamicElf {
        interpreter: NormalizedElfInterpreterPlan,
    },
    ForeignSharedLibrary(ForeignSharedLibraryRequest),
    WasmModule,
    WasmComponent,
}

impl ExecutableImageEmissionRequest {
    pub const fn direct(subsystem: u16) -> Self {
        Self::Direct {
            subsystem,
            code_signature_identifier: None,
        }
    }

    pub const fn foreign_shared_library(request: ForeignSharedLibraryRequest) -> Self {
        Self::ForeignSharedLibrary(request)
    }

    pub const fn wasm_module() -> Self {
        Self::WasmModule
    }

    pub const fn wasm_component() -> Self {
        Self::WasmComponent
    }

    pub fn code_signature_identifier(&self) -> Option<&str> {
        match self {
            Self::Direct {
                code_signature_identifier,
                ..
            } => code_signature_identifier.as_deref(),
            Self::DynamicElf { .. }
            | Self::ForeignSharedLibrary(_)
            | Self::WasmModule
            | Self::WasmComponent => None,
        }
    }

    pub const fn dynamic_elf(interpreter: NormalizedElfInterpreterPlan) -> Self {
        Self::DynamicElf { interpreter }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImageApplicationMetadataError {
    SubsystemMismatch,
    IdentifierMismatch,
    MissingGuiIdentifier,
    MissingIosIdentifier,
}

impl std::fmt::Display for ImageApplicationMetadataError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::SubsystemMismatch => "image request subsystem differs from application metadata",
            Self::IdentifierMismatch => {
                "image request code signature identifier differs from application metadata"
            }
            Self::MissingGuiIdentifier => {
                "signed macOS GUI image emission requires an application identifier"
            }
            Self::MissingIosIdentifier => {
                "iOS application emission requires a code signature identifier"
            }
        })
    }
}

impl std::error::Error for ImageApplicationMetadataError {}

impl ExecutableImageEmissionRequest {
    /// Settle application metadata for an explicit target profile. iOS
    /// applications always require a code signature identifier regardless of
    /// whether their intent is `Console` or `Gui`.
    pub fn settle_application_metadata_for_profile(
        &mut self,
        profile: TargetProfile,
        intent: Option<HostedApplicationIntent>,
        subsystem: u16,
        identifier: Option<&ApplicationIdentifier>,
    ) -> Result<(), ImageApplicationMetadataError> {
        self.settle_application_metadata(profile.native_target(), intent, subsystem, identifier)?;
        if profile.macho_platform().is_some_and(MachoPlatform::is_ios)
            && self.code_signature_identifier().is_none()
        {
            return Err(ImageApplicationMetadataError::MissingIosIdentifier);
        }
        Ok(())
    }

    pub fn settle_application_metadata(
        &mut self,
        target: NativeTarget,
        intent: Option<HostedApplicationIntent>,
        subsystem: u16,
        identifier: Option<&ApplicationIdentifier>,
    ) -> Result<(), ImageApplicationMetadataError> {
        if let Self::Direct {
            subsystem: requested_subsystem,
            code_signature_identifier,
        } = self
        {
            if *requested_subsystem != subsystem {
                return Err(ImageApplicationMetadataError::SubsystemMismatch);
            }
            if let (Some(authored), Some(requested)) =
                (identifier, code_signature_identifier.as_deref())
                && requested != authored.as_str()
            {
                return Err(ImageApplicationMetadataError::IdentifierMismatch);
            }
            if let Some(authored) = identifier
                && code_signature_identifier.is_none()
            {
                *code_signature_identifier = Some(authored.as_str().to_owned());
            }
        }
        if target.object_format == ObjectFormat::MachO
            && intent == Some(HostedApplicationIntent::Gui)
            && self.code_signature_identifier().is_none()
        {
            return Err(ImageApplicationMetadataError::MissingGuiIdentifier);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ios_console_image_requires_application_identifier() {
        let mut request = ExecutableImageEmissionRequest::direct(3);
        let error = request
            .settle_application_metadata_for_profile(
                TargetProfile::IosArm64,
                Some(HostedApplicationIntent::Console),
                3,
                None,
            )
            .unwrap_err();
        assert_eq!(error, ImageApplicationMetadataError::MissingIosIdentifier);

        let identifier = ApplicationIdentifier::new(b"com.omega.console-ios").unwrap();
        let mut signed = ExecutableImageEmissionRequest::direct(3);
        signed
            .settle_application_metadata_for_profile(
                TargetProfile::IosArm64,
                Some(HostedApplicationIntent::Console),
                3,
                Some(&identifier),
            )
            .unwrap();
        assert_eq!(
            signed.code_signature_identifier(),
            Some("com.omega.console-ios")
        );

        let mut macos_console = ExecutableImageEmissionRequest::direct(3);
        macos_console
            .settle_application_metadata_for_profile(
                TargetProfile::MacosArm64,
                Some(HostedApplicationIntent::Console),
                3,
                None,
            )
            .unwrap();
        assert_eq!(macos_console.code_signature_identifier(), None);
    }

    #[test]
    fn wasm_provider_export_name_formats_and_validates_canonical_coordinates() {
        assert_eq!(
            wasm_provider_export_name(Some("output_api"), "Output", "value").unwrap(),
            "output_api::Output::value"
        );
        assert_eq!(
            wasm_provider_export_name(Some("output_api"), "Output<u32>", "value").unwrap(),
            "output_api::Output<u32>::value"
        );
        assert_eq!(
            wasm_provider_export_name(Some("output_api"), "output_api::Output", "value").unwrap(),
            "output_api::Output::value"
        );
        assert_eq!(
            wasm_provider_export_name(None, "Output", "value").unwrap(),
            "Output::value"
        );
        assert!(wasm_provider_export_name(Some(""), "Output", "value").is_err());
        assert!(wasm_provider_export_name(Some("bad\0pkg"), "Output", "value").is_err());
        assert!(wasm_provider_export_name(Some("output_api"), "", "value").is_err());
        assert!(wasm_provider_export_name(Some("output_api"), "Output", "").is_err());
        assert!(wasm_provider_export_name(Some("output_api"), "Output", "val\0ue").is_err());
    }
}
