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
}
