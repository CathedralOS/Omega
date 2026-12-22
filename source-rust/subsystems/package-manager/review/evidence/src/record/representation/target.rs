// Frozen target identity and pointer geometry retained by representation evidence.
//
// We store the target profile, architecture, object format, and pointer layout
// directly in evidence records so offline consumers can compare representation
// demands without consulting host state, and map each profile back to
// `target::TargetProfile` for consistency checks in `validation`.

use crate::record::accessors::field_projection_accessors;
mod validation;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewRepresentationTargetProfile {
    LinuxArm64,
    LinuxX64,
    MacosArm64,
    WindowsX64,
    UefiX64,
    CrossPlatformCli,
    LocalUnchecked,
    MacosX64,
    WindowsArm64,
    Wasm32Wasi,
    Wasm32Freestanding,
    Wasm32WasiP2,
    Wasm64Wasi,
    Wasm64Freestanding,
    AlphaBootstrap,
    LinuxRiscv64,
    IosArm64,
    IosArm64Simulator,
}

impl PackageReviewRepresentationTargetProfile {
    pub(crate) fn backend_profile(self) -> target::TargetProfile {
        match self {
            Self::LinuxArm64 => target::TargetProfile::LinuxArm64,
            Self::LinuxX64 => target::TargetProfile::LinuxX64,
            Self::MacosArm64 => target::TargetProfile::MacosArm64,
            Self::MacosX64 => target::TargetProfile::MacosX64,
            Self::WindowsX64 => target::TargetProfile::WindowsX64,
            Self::WindowsArm64 => target::TargetProfile::WindowsArm64,
            Self::UefiX64 => target::TargetProfile::UefiX64,
            Self::CrossPlatformCli => target::TargetProfile::CrossPlatformCli,
            Self::LocalUnchecked => target::TargetProfile::LocalUnchecked,
            Self::Wasm32Wasi => target::TargetProfile::Wasm32Wasi,
            Self::Wasm32Freestanding => target::TargetProfile::Wasm32Freestanding,
            Self::Wasm32WasiP2 => target::TargetProfile::Wasm32WasiP2,
            Self::Wasm64Wasi => target::TargetProfile::Wasm64Wasi,
            Self::Wasm64Freestanding => target::TargetProfile::Wasm64Freestanding,
            Self::AlphaBootstrap => target::TargetProfile::AlphaBootstrap,
            Self::LinuxRiscv64 => target::TargetProfile::LinuxRiscv64,
            Self::IosArm64 => target::TargetProfile::IosArm64,
            Self::IosArm64Simulator => target::TargetProfile::IosArm64Simulator,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewRepresentationArchitecture {
    Aarch64,
    X86_64,
    Wasm32,
    Wasm64,
    Alpha,
    Riscv64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewRepresentationObjectFormat {
    Elf,
    MachO,
    Coff,
    WasmModule,
    WasmComponent,
    AlphaTape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewRepresentationTarget {
    pub profile: PackageReviewRepresentationTargetProfile,
    pub architecture: PackageReviewRepresentationArchitecture,
    pub object_format: PackageReviewRepresentationObjectFormat,
    pub pointer_size: u16, // In bytes; non-zero and a multiple of `pointer_alignment`.
    pub pointer_alignment: u16, // In bytes; must be a power of two.
}

impl PackageReviewRepresentationTarget {
    field_projection_accessors!(valued profile: PackageReviewRepresentationTargetProfile);
    field_projection_accessors!(valued architecture: PackageReviewRepresentationArchitecture);
    field_projection_accessors!(valued object_format: PackageReviewRepresentationObjectFormat);
    field_projection_accessors!(valued pointer_size: u16, pointer_alignment: u16);
}
