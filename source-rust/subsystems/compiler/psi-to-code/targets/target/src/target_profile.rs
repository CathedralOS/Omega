// Canonical deployment-profile catalog (`TargetProfile`), program-entry slot contracts, hosted syscall bundles, and realized `NativeTarget` triples.

use diagnostics::Diagnostic;

pub const CASE_TAG_BYTE_SIZE: u64 = 4;
pub const CASE_TAG_BYTE_ALIGNMENT: u64 = 4;

pub use language_core::native_call::{Architecture, ObjectFormat};

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TargetProfile {
    LinuxArm64,
    LinuxX64,
    MacosArm64,
    MacosX64,
    WindowsX64,
    WindowsArm64,
    UefiX64,
    CrossPlatformCli,
    LocalUnchecked,
    AlphaBootstrap,
    Wasm32Wasi,
    Wasm32Freestanding,
    Wasm32WasiP2,
    Wasm64Wasi,
    Wasm64Freestanding,
    LinuxRiscv64,
    IosArm64,
    IosArm64Simulator,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TargetPlatformFamily {
    Linux,
    Macos,
    Ios,
    Windows,
    Uefi,
    Wasm,
    Alpha,
    CompilerAbstract,
}

/// Apple Mach-O `LC_BUILD_VERSION` platform discriminator for Darwin targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum MachoPlatform {
    #[default]
    Macos,
    Ios,
    IosSimulator,
}

impl MachoPlatform {
    /// Mach-O `PLATFORM_*` constant written into `LC_BUILD_VERSION`.
    pub const fn build_version_platform_id(self) -> u32 {
        match self {
            Self::Macos => 1,        // PLATFORM_MACOS
            Self::Ios => 2,          // PLATFORM_IOS
            Self::IosSimulator => 7, // PLATFORM_IOSSIMULATOR
        }
    }

    /// Packed `XXXX.YY.ZZ` (`major << 16 | minor << 8 | patch`) minimum OS version.
    pub const fn minos_version(self) -> u32 {
        match self {
            Self::Macos => 13 << 16,
            Self::Ios | Self::IosSimulator => 17 << 16,
        }
    }

    /// Packed `XXXX.YY.ZZ` SDK version written into `LC_BUILD_VERSION`.
    pub const fn sdk_version(self) -> u32 {
        self.minos_version()
    }

    /// `CFBundleSupportedPlatforms` entry for iOS bundles (`None` for macOS).
    pub const fn ios_supported_platform_name(self) -> Option<&'static str> {
        match self {
            Self::Macos => None,
            Self::Ios => Some("iPhoneOS"),
            Self::IosSimulator => Some("iPhoneSimulator"),
        }
    }

    pub const fn is_ios(self) -> bool {
        matches!(self, Self::Ios | Self::IosSimulator)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetProfileIdentity(&'static str);

impl TargetProfileIdentity {
    pub const fn as_str(self) -> &'static str {
        self.0
    }
}

pub use semantic_vocabulary::{
    ProgramEntryArgument, ProgramEntrySchema, ProgramStorageEntryRootRole,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgramEntryCallingConvention {
    MicrosoftX64,
    Aapcs64,
    SystemVAMD64,
    WasmCore,
    WasmCanonicalAbi,
    Alpha,
    RiscvLp64d,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ProgramEntryPhysicalContractPackage {
    UefiX64,
    MacosArm64,
    MacosX64,
    LinuxX86_64,
    LinuxArm64,
    WindowsX64,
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

impl ProgramEntryPhysicalContractPackage {
    pub const fn manifest_identity(self) -> &'static str {
        match self {
            Self::AlphaBootstrap => "omega::language::system::targets::alpha_bootstrap::entry",
            Self::UefiX64 => "omega::language::system::targets::uefi_x86_64::entry",
            Self::MacosArm64 => "omega::language::system::targets::macos_arm64::entry",
            Self::IosArm64 => "omega::language::system::targets::ios_arm64::entry",
            Self::IosArm64Simulator => {
                "omega::language::system::targets::ios_arm64_simulator::entry"
            }
            Self::MacosX64 => "omega::language::system::targets::macos_x86_64::entry",
            Self::LinuxX86_64 => "omega::language::system::targets::linux_x86_64::entry",
            Self::LinuxArm64 => "omega::language::system::targets::linux_arm64::entry",
            Self::LinuxRiscv64 => "omega::language::system::targets::linux_riscv64::entry",
            Self::WindowsX64 => "omega::language::system::targets::windows_x86_64::entry",
            Self::WindowsArm64 => "omega::language::system::targets::windows_arm64::entry",
            Self::Wasm32Wasi => "omega::language::system::targets::wasm32_wasi::entry",
            Self::Wasm32Freestanding => {
                "omega::language::system::targets::wasm32_freestanding::entry"
            }
            Self::Wasm32WasiP2 => "omega::language::system::targets::wasm32_wasi_p2::entry",
            Self::Wasm64Wasi => "omega::language::system::targets::wasm64_wasi::entry",
            Self::Wasm64Freestanding => {
                "omega::language::system::targets::wasm64_freestanding::entry"
            }
        }
    }

    pub const fn package_relative_source(self) -> &'static str {
        self.contract_source().0
    }

    /// The profile's logical filename and its installed source come from the same selection.
    pub(crate) const fn contract_source(self) -> (&'static str, &'static [u8]) {
        macro_rules! source {
            ($path:literal) => {
                (
                    $path,
                    include_bytes!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../../../../../../source/library/system/",
                        $path
                    )),
                )
            };
        }
        match self {
            Self::AlphaBootstrap => source!("entry/platforms/alpha_bootstrap/entry.omg"),
            Self::UefiX64 => source!("entry/platforms/uefi/x86_64/entry.omg"),
            Self::MacosArm64 => source!("entry/platforms/darwin/arm64/entry.omg"),
            Self::IosArm64 => source!("entry/platforms/darwin/ios_arm64/entry.omg"),
            Self::IosArm64Simulator => {
                source!("entry/platforms/darwin/ios_arm64_simulator/entry.omg")
            }
            Self::MacosX64 => source!("entry/platforms/darwin/x86_64/entry.omg"),
            Self::LinuxX86_64 => source!("entry/platforms/linux/x86_64/entry.omg"),
            Self::LinuxArm64 => source!("entry/platforms/linux/arm64/entry.omg"),
            Self::LinuxRiscv64 => source!("entry/platforms/linux/riscv64/entry.omg"),
            Self::WindowsX64 => source!("entry/platforms/windows/x86_64/entry.omg"),
            Self::WindowsArm64 => source!("entry/platforms/windows/arm64/entry.omg"),
            Self::Wasm32Wasi => source!("entry/platforms/wasm/wasm32_wasi/entry.omg"),
            Self::Wasm32Freestanding => {
                source!("entry/platforms/wasm/wasm32_freestanding/entry.omg")
            }
            Self::Wasm32WasiP2 => source!("entry/platforms/wasm/wasm32_wasi_p2/entry.omg"),
            Self::Wasm64Wasi => source!("entry/platforms/wasm/wasm64_wasi/entry.omg"),
            Self::Wasm64Freestanding => {
                source!("entry/platforms/wasm/wasm64_freestanding/entry.omg")
            }
        }
    }

    pub const fn contract_name(self) -> &'static str {
        match self {
            Self::AlphaBootstrap => "Alpha bootstrap",
            Self::UefiX64 => "UEFI",
            Self::MacosArm64 => "macOS ARM64",
            Self::IosArm64 => "iOS ARM64",
            Self::IosArm64Simulator => "iOS ARM64 Simulator",
            Self::MacosX64 => "macOS x86-64",
            Self::LinuxX86_64 => "Linux x86-64",
            Self::LinuxArm64 => "Linux ARM64",
            Self::LinuxRiscv64 => "Linux RISC-V 64",
            Self::WindowsX64 => "Windows x86-64",
            Self::WindowsArm64 => "Windows ARM64",
            Self::Wasm32Wasi => "Wasm32 WASI",
            Self::Wasm32Freestanding => "Wasm32 Freestanding",
            Self::Wasm32WasiP2 => "Wasm32 WASI Preview 2",
            Self::Wasm64Wasi => "Wasm64 WASI",
            Self::Wasm64Freestanding => "Wasm64 Freestanding",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostedIntrinsicBundle {
    LinuxArm64,
    LinuxX64,
    MacosArm64,
    MacosX64,
    LinuxRiscv64,
    AlphaBootstrap,
}

impl HostedIntrinsicBundle {
    pub const ALL: [Self; 6] = [
        Self::LinuxArm64,
        Self::LinuxX64,
        Self::MacosArm64,
        Self::MacosX64,
        Self::LinuxRiscv64,
        Self::AlphaBootstrap,
    ];

    pub const fn target_profile(self) -> TargetProfile {
        match self {
            Self::LinuxArm64 => TargetProfile::LinuxArm64,
            Self::LinuxRiscv64 => TargetProfile::LinuxRiscv64,
            Self::LinuxX64 => TargetProfile::LinuxX64,
            Self::MacosArm64 => TargetProfile::MacosArm64,
            Self::MacosX64 => TargetProfile::MacosX64,
            Self::AlphaBootstrap => TargetProfile::AlphaBootstrap,
        }
    }

    pub const fn target_name(self) -> &'static str {
        self.target_profile().target_name()
    }

    pub fn from_target_name(target_name: &str) -> Option<Self> {
        match target_name {
            "linux_arm64" => Some(Self::LinuxArm64),
            "linux_riscv64" => Some(Self::LinuxRiscv64),
            "linux_x86_64" => Some(Self::LinuxX64),
            "macos_arm64" => Some(Self::MacosArm64),
            "macos_x86_64" => Some(Self::MacosX64),
            "alpha_bootstrap" => Some(Self::AlphaBootstrap),
            _ => None,
        }
    }

    pub const fn from_native_target(target: NativeTarget) -> Option<Self> {
        if target.pointer_size != 8 || target.pointer_alignment != 8 {
            return None;
        }
        match (target.architecture, target.object_format) {
            (Architecture::Aarch64, ObjectFormat::Elf) => Some(Self::LinuxArm64),
            (Architecture::X86_64, ObjectFormat::Elf) => Some(Self::LinuxX64),
            (Architecture::Aarch64, ObjectFormat::MachO) => Some(Self::MacosArm64),
            (Architecture::X86_64, ObjectFormat::MachO) => Some(Self::MacosX64),
            (Architecture::Riscv64, ObjectFormat::Elf) => Some(Self::LinuxRiscv64),
            (Architecture::Alpha, ObjectFormat::AlphaTape) => Some(Self::AlphaBootstrap),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProgramEntrySlotDeclaration {
    pub owner: TargetProfile,
    pub slot_name: &'static str,
    pub schema: ProgramEntrySchema,
    pub semantic_arrival_requirement: &'static str, // Stable semantic installation edge; never the platform ABI.
    pub physical_arrival_requirement: Option<&'static str>, // Target-fixed physical environment arrival.
    pub physical_contract_package: Option<ProgramEntryPhysicalContractPackage>, // Exact closed toolchain package that owns the physical requirement.
    pub boundary_schema: Option<&'static str>, // Source boundary schema whose evaluated `Calling<C>` plan owns the physical entry contract.
    pub physical_calling_convention: Option<ProgramEntryCallingConvention>, // Calling convention for the target-fixed physical arrival.
    pub semantic_calling_convention: Option<ProgramEntryCallingConvention>, // Private ABI used by the generated bridge to call the selected semantic continuation.
    pub visible_parameters: &'static [ProgramEntryArgument],
}

pub struct ProgramEntrySlots;

impl ProgramEntrySlots {
    pub fn resolve(slot: &str) -> Result<ProgramEntrySlotDeclaration, String> {
        let semantic_vocabulary::ProgramEntrySlotName { owner, name } =
            semantic_vocabulary::ProgramEntrySlotName::parse(slot).ok_or_else(|| {
                format!(
                    "root slot `{slot}` is not target-qualified; expected `target::ProgramEntry`"
                )
            })?;
        let profile = TargetProfile::from_root_slot_owner(owner).map_err(|_| {
            format!("root slot `{slot}` belongs to unknown target profile `{owner}`")
        })?;
        let required = profile.required_root_slot(name).ok_or_else(|| {
            format!(
                "target profile `{}` declares no required root slot `{slot}`",
                profile.target_name()
            )
        })?;
        required.program_entry().ok_or_else(|| {
            format!("root slot `{slot}` does not have a supported ProgramEntry signature")
        })
    }
}

impl semantic_vocabulary::ProgramEntrySourceCatalog for ProgramEntrySlots {
    fn source_contract(
        &self,
        slot: &str,
    ) -> Result<semantic_vocabulary::ProgramEntrySourceContract, String> {
        Ok(Self::resolve(slot)?.source_contract())
    }
}

impl ProgramEntrySlotDeclaration {
    pub const fn source_contract(self) -> semantic_vocabulary::ProgramEntrySourceContract {
        semantic_vocabulary::ProgramEntrySourceContract {
            owner: self.owner.root_slot_owner_name(),
            slot_name: self.slot_name,
            schema: self.schema,
            semantic_arrival_requirement: self.semantic_arrival_requirement,
            visible_parameters: self.visible_parameters,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetRequiredRootSlotDeclaration {
    ProgramEntry(ProgramEntrySlotDeclaration),
}

impl TargetRequiredRootSlotDeclaration {
    pub const fn owner(self) -> TargetProfile {
        match self {
            Self::ProgramEntry(slot) => slot.owner,
        }
    }

    pub const fn slot_name(self) -> &'static str {
        match self {
            Self::ProgramEntry(slot) => slot.slot_name,
        }
    }

    pub const fn program_entry(self) -> Option<ProgramEntrySlotDeclaration> {
        match self {
            Self::ProgramEntry(slot) => Some(slot),
        }
    }
}

impl From<ProgramEntrySlotDeclaration> for TargetRequiredRootSlotDeclaration {
    fn from(slot: ProgramEntrySlotDeclaration) -> Self {
        Self::ProgramEntry(slot)
    }
}

impl TargetProfile {
    pub fn admit_address_representation(self) -> Result<(), String> {
        if self
            .address_model()
            .is_some_and(|model| !matches!(model.bits(), Some(32 | 64)))
        {
            return Err(format!(
                "target `{}` address model has no supported Terminal representation",
                self.target_name()
            ));
        }
        Ok(())
    }

    pub fn address_model(self) -> Option<semantic_vocabulary::IntegerType> {
        match self {
            Self::Wasm32Wasi | Self::Wasm32Freestanding | Self::Wasm32WasiP2 => {
                semantic_vocabulary::IntegerType::address(32).ok()
            }
            Self::LinuxArm64
            | Self::LinuxRiscv64
            | Self::LinuxX64
            | Self::MacosArm64
            | Self::MacosX64
            | Self::IosArm64
            | Self::IosArm64Simulator
            | Self::WindowsX64
            | Self::WindowsArm64
            | Self::UefiX64
            | Self::Wasm64Wasi
            | Self::Wasm64Freestanding
            // Alpha address operands are eight-byte offsets into its byte memory.
            | Self::AlphaBootstrap => semantic_vocabulary::IntegerType::address(64).ok(),
            Self::CrossPlatformCli | Self::LocalUnchecked => None,
        }
    }

    pub const ALL: [Self; 18] = [
        Self::LinuxArm64,
        Self::LinuxX64,
        Self::MacosArm64,
        Self::MacosX64,
        Self::WindowsX64,
        Self::WindowsArm64,
        Self::UefiX64,
        Self::CrossPlatformCli,
        Self::LocalUnchecked,
        Self::AlphaBootstrap,
        Self::Wasm32Wasi,
        Self::Wasm32Freestanding,
        Self::Wasm32WasiP2,
        Self::Wasm64Wasi,
        Self::Wasm64Freestanding,
        Self::LinuxRiscv64,
        Self::IosArm64,
        Self::IosArm64Simulator,
    ];

    pub const fn platform_family(self) -> TargetPlatformFamily {
        match self {
            Self::LinuxArm64 | Self::LinuxRiscv64 | Self::LinuxX64 => TargetPlatformFamily::Linux,
            Self::MacosArm64 | Self::MacosX64 => TargetPlatformFamily::Macos,
            Self::IosArm64 | Self::IosArm64Simulator => TargetPlatformFamily::Ios,
            Self::WindowsX64 | Self::WindowsArm64 => TargetPlatformFamily::Windows,
            Self::UefiX64 => TargetPlatformFamily::Uefi,
            Self::Wasm32Wasi
            | Self::Wasm32Freestanding
            | Self::Wasm32WasiP2
            | Self::Wasm64Wasi
            | Self::Wasm64Freestanding => TargetPlatformFamily::Wasm,
            Self::AlphaBootstrap => TargetPlatformFamily::Alpha,
            Self::CrossPlatformCli | Self::LocalUnchecked => TargetPlatformFamily::CompilerAbstract,
        }
    }

    pub const fn macho_platform(self) -> Option<MachoPlatform> {
        match self {
            Self::MacosArm64 | Self::MacosX64 => Some(MachoPlatform::Macos),
            Self::IosArm64 => Some(MachoPlatform::Ios),
            Self::IosArm64Simulator => Some(MachoPlatform::IosSimulator),
            Self::LinuxArm64
            | Self::LinuxRiscv64
            | Self::LinuxX64
            | Self::WindowsX64
            | Self::WindowsArm64
            | Self::UefiX64
            | Self::CrossPlatformCli
            | Self::LocalUnchecked
            | Self::AlphaBootstrap
            | Self::Wasm32Wasi
            | Self::Wasm32Freestanding
            | Self::Wasm32WasiP2
            | Self::Wasm64Wasi
            | Self::Wasm64Freestanding => None,
        }
    }

    pub const fn is_ios(self) -> bool {
        matches!(self.platform_family(), TargetPlatformFamily::Ios)
    }

    pub const fn is_wasm(self) -> bool {
        matches!(self.platform_family(), TargetPlatformFamily::Wasm)
    }

    pub const fn is_64bit_wasm(self) -> bool {
        matches!(self, Self::Wasm64Wasi | Self::Wasm64Freestanding)
    }

    /// The one-byte profile tag that package and image identities hash.
    pub const fn identity_tag(self) -> u8 {
        match self {
            Self::LinuxArm64 => 1,
            Self::LinuxX64 => 2,
            Self::MacosArm64 => 3,
            Self::WindowsX64 => 4,
            Self::UefiX64 => 5,
            Self::CrossPlatformCli => 6,
            Self::LocalUnchecked => 7,
            Self::AlphaBootstrap => 8,
            Self::MacosX64 => 9,
            Self::WindowsArm64 => 10,
            Self::Wasm32Wasi => 11,
            Self::Wasm32Freestanding => 12,
            Self::Wasm32WasiP2 => 13,
            Self::Wasm64Wasi => 14,
            Self::Wasm64Freestanding => 15,
            Self::LinuxRiscv64 => 16,
            Self::IosArm64 => 17,
            Self::IosArm64Simulator => 18,
        }
    }

    pub const fn identity(self) -> TargetProfileIdentity {
        TargetProfileIdentity(match self {
            Self::LinuxArm64 => "omega.target-profile.v1:linux_arm64",
            Self::LinuxRiscv64 => "omega.target-profile.v1:linux_riscv64",
            Self::LinuxX64 => "omega.target-profile.v1:linux_x86_64",
            Self::MacosArm64 => "omega.target-profile.v1:macos_arm64",
            Self::MacosX64 => "omega.target-profile.v1:macos_x86_64",
            Self::IosArm64 => "omega.target-profile.v1:ios_arm64",
            Self::IosArm64Simulator => "omega.target-profile.v1:ios_arm64_simulator",
            Self::WindowsX64 => "omega.target-profile.v1:windows_x86_64",
            Self::WindowsArm64 => "omega.target-profile.v1:windows_arm64",
            Self::UefiX64 => "omega.target-profile.v1:uefi_x86_64",
            Self::CrossPlatformCli => "omega.target-profile.v1:cross_platform_cli",
            Self::LocalUnchecked => "omega.target-profile.v1:local_unchecked",
            Self::AlphaBootstrap => "omega.target-profile.v1:alpha_bootstrap",
            Self::Wasm32Wasi => "omega.target-profile.v1:wasm32_wasi",
            Self::Wasm32Freestanding => "omega.target-profile.v1:wasm32_freestanding",
            Self::Wasm32WasiP2 => "omega.target-profile.v1:wasm32_wasi_p2",
            Self::Wasm64Wasi => "omega.target-profile.v1:wasm64_wasi",
            Self::Wasm64Freestanding => "omega.target-profile.v1:wasm64_freestanding",
        })
    }

    pub fn host() -> Self {
        Self::host_if_supported().expect("unsupported host profile for Omega native planning")
    }

    pub fn host_if_supported() -> Option<Self> {
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Self::MacosArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
            Some(Self::MacosX64)
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            Some(Self::LinuxArm64)
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            Some(Self::LinuxX64)
        } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
            Some(Self::WindowsX64)
        } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
            Some(Self::WindowsArm64)
        } else {
            None
        }
    }

    pub fn from_omega_target_name(target_name: Option<&str>) -> Result<Self, Diagnostic> {
        let Some(target_name) = target_name else {
            return Ok(Self::host());
        };
        Self::from_canonical_target_name(target_name).map_err(|_| {
            Diagnostic::error(format!(
                "unknown target profile `{target_name}`; expected linux_arm64, linux_riscv64, linux_x86_64, macos_arm64, macos_x86_64, ios_arm64, ios_arm64_simulator, windows_x86_64, windows_arm64, uefi_x86_64, cross_platform_cli, local_unchecked, alpha_bootstrap, wasm32_wasi, wasm32_freestanding, wasm32_wasi_p2, wasm64_wasi, or wasm64_freestanding"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProfileInvalid)
        })
    }

    pub fn from_canonical_target_name(target_name: &str) -> Result<Self, Diagnostic> {
        match target_name {
            "linux_arm64" => Ok(Self::LinuxArm64),
            "linux_riscv64" => Ok(Self::LinuxRiscv64),
            "linux_x86_64" => Ok(Self::LinuxX64),
            "macos_arm64" => Ok(Self::MacosArm64),
            "macos_x86_64" => Ok(Self::MacosX64),
            "ios_arm64" => Ok(Self::IosArm64),
            "ios_arm64_simulator" => Ok(Self::IosArm64Simulator),
            "windows_x86_64" => Ok(Self::WindowsX64),
            "windows_arm64" => Ok(Self::WindowsArm64),
            "uefi_x86_64" => Ok(Self::UefiX64),
            "cross_platform_cli" => Ok(Self::CrossPlatformCli),
            "local_unchecked" => Ok(Self::LocalUnchecked),
            "alpha_bootstrap" => Ok(Self::AlphaBootstrap),
            "wasm32_wasi" => Ok(Self::Wasm32Wasi),
            "wasm32_freestanding" => Ok(Self::Wasm32Freestanding),
            "wasm32_wasi_p2" => Ok(Self::Wasm32WasiP2),
            "wasm64_wasi" => Ok(Self::Wasm64Wasi),
            "wasm64_freestanding" => Ok(Self::Wasm64Freestanding),
            _ => Err(Diagnostic::error(format!(
                "unknown canonical target profile `{target_name}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProfileInvalid)),
        }
    }

    pub fn from_root_slot_owner(owner: &str) -> Result<Self, Diagnostic> {
        Self::from_canonical_target_name(owner).map_err(|_| {
            Diagnostic::error(format!("unknown target root-slot owner `{owner}`"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProfileInvalid)
        })
    }

    pub const fn target_name(self) -> &'static str {
        match self {
            Self::LinuxArm64 => "linux_arm64",
            Self::LinuxRiscv64 => "linux_riscv64",
            Self::LinuxX64 => "linux_x86_64",
            Self::MacosArm64 => "macos_arm64",
            Self::MacosX64 => "macos_x86_64",
            Self::IosArm64 => "ios_arm64",
            Self::IosArm64Simulator => "ios_arm64_simulator",
            Self::WindowsX64 => "windows_x86_64",
            Self::WindowsArm64 => "windows_arm64",
            Self::UefiX64 => "uefi_x86_64",
            Self::CrossPlatformCli => "cross_platform_cli",
            Self::LocalUnchecked => "local_unchecked",
            Self::AlphaBootstrap => "alpha_bootstrap",
            Self::Wasm32Wasi => "wasm32_wasi",
            Self::Wasm32Freestanding => "wasm32_freestanding",
            Self::Wasm32WasiP2 => "wasm32_wasi_p2",
            Self::Wasm64Wasi => "wasm64_wasi",
            Self::Wasm64Freestanding => "wasm64_freestanding",
        }
    }

    pub const fn build_case_name(self) -> &'static str {
        match self {
            Self::LinuxArm64 => "LinuxArm64",
            Self::LinuxRiscv64 => "LinuxRiscv64",
            Self::LinuxX64 => "LinuxX86_64",
            Self::MacosArm64 => "MacosArm64",
            Self::MacosX64 => "MacosX86_64",
            Self::IosArm64 => "IosArm64",
            Self::IosArm64Simulator => "IosArm64Simulator",
            Self::WindowsX64 => "WindowsX86_64",
            Self::WindowsArm64 => "WindowsArm64",
            Self::UefiX64 => "UefiX86_64",
            Self::CrossPlatformCli => "CrossPlatformCli",
            Self::LocalUnchecked => "LocalUnchecked",
            Self::AlphaBootstrap => "AlphaBootstrap",
            Self::Wasm32Wasi => "Wasm32Wasi",
            Self::Wasm32Freestanding => "Wasm32Freestanding",
            Self::Wasm32WasiP2 => "Wasm32WasiP2",
            Self::Wasm64Wasi => "Wasm64Wasi",
            Self::Wasm64Freestanding => "Wasm64Freestanding",
        }
    }

    pub fn from_build_case_name(case: &str) -> Option<Self> {
        match case {
            "LinuxArm64" => Some(Self::LinuxArm64),
            "LinuxRiscv64" => Some(Self::LinuxRiscv64),
            "LinuxX86_64" => Some(Self::LinuxX64),
            "MacosArm64" => Some(Self::MacosArm64),
            "MacosX86_64" => Some(Self::MacosX64),
            "IosArm64" => Some(Self::IosArm64),
            "IosArm64Simulator" => Some(Self::IosArm64Simulator),
            "WindowsX86_64" => Some(Self::WindowsX64),
            "WindowsArm64" => Some(Self::WindowsArm64),
            "UefiX86_64" => Some(Self::UefiX64),
            "CrossPlatformCli" => Some(Self::CrossPlatformCli),
            "LocalUnchecked" => Some(Self::LocalUnchecked),
            "AlphaBootstrap" => Some(Self::AlphaBootstrap),
            "Wasm32Wasi" => Some(Self::Wasm32Wasi),
            "Wasm32Freestanding" => Some(Self::Wasm32Freestanding),
            "Wasm32WasiP2" => Some(Self::Wasm32WasiP2),
            "Wasm64Wasi" => Some(Self::Wasm64Wasi),
            "Wasm64Freestanding" => Some(Self::Wasm64Freestanding),
            _ => None,
        }
    }

    pub const fn root_slot_owner_name(self) -> &'static str {
        match self {
            Self::LinuxArm64 => "linux_arm64",
            Self::LinuxRiscv64 => "linux_riscv64",
            Self::LinuxX64 => "linux_x86_64",
            Self::MacosArm64 => "macos_arm64",
            Self::MacosX64 => "macos_x86_64",
            Self::IosArm64 => "ios_arm64",
            Self::IosArm64Simulator => "ios_arm64_simulator",
            Self::WindowsX64 => "windows_x86_64",
            Self::WindowsArm64 => "windows_arm64",
            Self::UefiX64 => "uefi_x86_64",
            Self::CrossPlatformCli => "cross_platform_cli",
            Self::LocalUnchecked => "local_unchecked",
            Self::AlphaBootstrap => "alpha_bootstrap",
            Self::Wasm32Wasi => "wasm32_wasi",
            Self::Wasm32Freestanding => "wasm32_freestanding",
            Self::Wasm32WasiP2 => "wasm32_wasi_p2",
            Self::Wasm64Wasi => "wasm64_wasi",
            Self::Wasm64Freestanding => "wasm64_freestanding",
        }
    }

    /// Windows programs bind their DLL imports through a PE import table.
    pub const fn imports_through_pe(self) -> bool {
        matches!(self, Self::WindowsX64 | Self::WindowsArm64)
    }

    pub fn native_realization(self) -> Option<NativeTarget> {
        Some(self.native_target())
    }

    pub fn layout_target_facts(self) -> Option<layout_plans::LayoutTargetFacts> {
        self.address_model()?;
        let native = self.native_realization()?;
        Some(layout_plans::LayoutTargetFacts {
            profile: self.target_name().to_owned(),
            pointer_size: native.pointer_size as u64,
            pointer_alignment: native.pointer_alignment as u64,
            case_tag_size: CASE_TAG_BYTE_SIZE,
            case_tag_alignment: CASE_TAG_BYTE_ALIGNMENT,
            little_endian: true,
        })
    }

    pub fn native_target(self) -> NativeTarget {
        match self {
            Self::LinuxArm64 => NativeTarget::linux_arm64(),
            Self::LinuxRiscv64 => NativeTarget::linux_riscv64(),
            Self::LinuxX64 => NativeTarget::linux_x64(),
            Self::MacosArm64 => NativeTarget::macos_arm64(),
            Self::MacosX64 => NativeTarget::macos_x64(),
            Self::IosArm64 => NativeTarget::ios_arm64(),
            Self::IosArm64Simulator => NativeTarget::ios_arm64_simulator(),
            Self::WindowsX64 => NativeTarget::windows_x64(),
            Self::WindowsArm64 => NativeTarget::windows_arm64(),
            Self::UefiX64 => NativeTarget::uefi_x64(),
            Self::CrossPlatformCli | Self::LocalUnchecked => NativeTarget::host(),
            Self::Wasm32Wasi => NativeTarget::wasm32_wasi(),
            Self::Wasm32Freestanding => NativeTarget::wasm32_freestanding(),
            Self::Wasm32WasiP2 => NativeTarget::wasm32_wasi_p2(),
            Self::Wasm64Wasi => NativeTarget::wasm64_wasi(),
            Self::Wasm64Freestanding => NativeTarget::wasm64_freestanding(),
            Self::AlphaBootstrap => NativeTarget::alpha_bootstrap(),
        }
    }

    pub const fn program_entry_slot(self) -> ProgramEntrySlotDeclaration {
        const NO_ARGUMENTS: &[ProgramEntryArgument] = &[];
        const STORAGE_ARGUMENTS: &[ProgramEntryArgument] = &[
            ProgramEntryArgument {
                requirement_parameter: 0,
                role: ProgramStorageEntryRootRole::Image,
            },
            ProgramEntryArgument {
                requirement_parameter: 1,
                role: ProgramStorageEntryRootRole::InitialStorage,
            },
        ];
        let (
            schema,
            visible_parameters,
            boundary_schema,
            physical_arrival_requirement,
            physical_contract_package,
            physical_calling_convention,
            semantic_calling_convention,
        ) = match self {
            Self::UefiX64 => (
                ProgramEntrySchema::ProgramStorageApplication,
                STORAGE_ARGUMENTS,
                Some("targets::uefi_x86_64::UefiApplication"),
                Some("targets::uefi_x86_64::UefiPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::UefiX64),
                Some(ProgramEntryCallingConvention::MicrosoftX64),
                Some(ProgramEntryCallingConvention::MicrosoftX64),
            ),
            Self::MacosArm64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::macos_arm64::MacosApplication"),
                Some("targets::macos_arm64::MacosArm64PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::MacosArm64),
                Some(ProgramEntryCallingConvention::Aapcs64),
                Some(ProgramEntryCallingConvention::Aapcs64),
            ),
            Self::IosArm64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::ios_arm64::IosArm64Application"),
                Some("targets::ios_arm64::IosArm64PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::IosArm64),
                Some(ProgramEntryCallingConvention::Aapcs64),
                Some(ProgramEntryCallingConvention::Aapcs64),
            ),
            Self::IosArm64Simulator => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::ios_arm64_simulator::IosArm64SimulatorApplication"),
                Some("targets::ios_arm64_simulator::IosArm64SimulatorPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::IosArm64Simulator),
                Some(ProgramEntryCallingConvention::Aapcs64),
                Some(ProgramEntryCallingConvention::Aapcs64),
            ),
            Self::LinuxX64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::linux_x86_64::LinuxX86_64Application"),
                Some("targets::linux_x86_64::LinuxX86_64PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::LinuxX86_64),
                Some(ProgramEntryCallingConvention::SystemVAMD64),
                Some(ProgramEntryCallingConvention::SystemVAMD64),
            ),
            Self::LinuxArm64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::linux_arm64::LinuxArm64Application"),
                Some("targets::linux_arm64::LinuxArm64PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::LinuxArm64),
                Some(ProgramEntryCallingConvention::Aapcs64),
                Some(ProgramEntryCallingConvention::Aapcs64),
            ),
            Self::LinuxRiscv64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::linux_riscv64::LinuxRiscv64Application"),
                Some("targets::linux_riscv64::LinuxRiscv64PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::LinuxRiscv64),
                Some(ProgramEntryCallingConvention::RiscvLp64d),
                Some(ProgramEntryCallingConvention::RiscvLp64d),
            ),
            Self::MacosX64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::macos_x86_64::MacosX64Application"),
                Some("targets::macos_x86_64::MacosX64PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::MacosX64),
                Some(ProgramEntryCallingConvention::SystemVAMD64),
                Some(ProgramEntryCallingConvention::SystemVAMD64),
            ),
            Self::WindowsX64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::windows_x86_64::WindowsX86_64Application"),
                Some("targets::windows_x86_64::WindowsProcessEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::WindowsX64),
                Some(ProgramEntryCallingConvention::MicrosoftX64),
                Some(ProgramEntryCallingConvention::MicrosoftX64),
            ),
            // The Windows ARM64 loader calls the entry like an ordinary AAPCS64
            // function and maps the returned w0 to the process exit code.
            Self::WindowsArm64 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::windows_arm64::WindowsArm64Application"),
                Some("targets::windows_arm64::WindowsArm64ProcessEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::WindowsArm64),
                Some(ProgramEntryCallingConvention::Aapcs64),
                Some(ProgramEntryCallingConvention::Aapcs64),
            ),
            Self::AlphaBootstrap => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::alpha_bootstrap::AlphaBootstrapApplication"),
                Some("targets::alpha_bootstrap::AlphaBootstrapPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::AlphaBootstrap),
                Some(ProgramEntryCallingConvention::Alpha),
                Some(ProgramEntryCallingConvention::Alpha),
            ),
            Self::Wasm32Wasi => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::wasm32_wasi::Wasm32WasiApplication"),
                Some("targets::wasm32_wasi::Wasm32WasiPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::Wasm32Wasi),
                Some(ProgramEntryCallingConvention::WasmCore),
                Some(ProgramEntryCallingConvention::WasmCore),
            ),
            Self::Wasm32Freestanding => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::wasm32_freestanding::Wasm32FreestandingApplication"),
                Some("targets::wasm32_freestanding::Wasm32FreestandingPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::Wasm32Freestanding),
                Some(ProgramEntryCallingConvention::WasmCore),
                Some(ProgramEntryCallingConvention::WasmCore),
            ),
            Self::Wasm32WasiP2 => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::wasm32_wasi_p2::Wasm32WasiP2Application"),
                Some("targets::wasm32_wasi_p2::Wasm32WasiP2PhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::Wasm32WasiP2),
                Some(ProgramEntryCallingConvention::WasmCanonicalAbi),
                Some(ProgramEntryCallingConvention::WasmCanonicalAbi),
            ),
            Self::Wasm64Wasi => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::wasm64_wasi::Wasm64WasiApplication"),
                Some("targets::wasm64_wasi::Wasm64WasiPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::Wasm64Wasi),
                Some(ProgramEntryCallingConvention::WasmCore),
                Some(ProgramEntryCallingConvention::WasmCore),
            ),
            Self::Wasm64Freestanding => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                Some("targets::wasm64_freestanding::Wasm64FreestandingApplication"),
                Some("targets::wasm64_freestanding::Wasm64FreestandingPhysicalEntry::enter"),
                Some(ProgramEntryPhysicalContractPackage::Wasm64Freestanding),
                Some(ProgramEntryCallingConvention::WasmCore),
                Some(ProgramEntryCallingConvention::WasmCore),
            ),
            Self::CrossPlatformCli | Self::LocalUnchecked => (
                ProgramEntrySchema::HostedApplication,
                NO_ARGUMENTS,
                None,
                None,
                None,
                None,
                None,
            ),
        };
        let semantic_arrival_requirement = match self {
            Self::UefiX64 => "targets::uefi_x86_64::UefiStorageEntry::enter",
            Self::MacosArm64
            | Self::IosArm64
            | Self::IosArm64Simulator
            | Self::LinuxX64
            | Self::LinuxArm64
            | Self::LinuxRiscv64
            | Self::MacosX64
            | Self::WindowsX64
            | Self::WindowsArm64
            | Self::AlphaBootstrap
            | Self::Wasm32Wasi
            | Self::Wasm32Freestanding
            | Self::Wasm32WasiP2
            | Self::Wasm64Wasi
            | Self::Wasm64Freestanding
            | Self::CrossPlatformCli
            | Self::LocalUnchecked => "HostedProgramEntry::enter",
        };
        ProgramEntrySlotDeclaration {
            owner: self,
            slot_name: "ProgramEntry",
            schema,
            semantic_arrival_requirement,
            physical_arrival_requirement,
            physical_contract_package,
            boundary_schema,
            physical_calling_convention,
            semantic_calling_convention,
            visible_parameters,
        }
    }

    pub const fn alternate_entry_slot(self) -> Option<ProgramEntrySlotDeclaration> {
        const UEFI_PHYSICAL_ARGUMENTS: &[ProgramEntryArgument] = &[
            ProgramEntryArgument {
                requirement_parameter: 0,
                role: ProgramStorageEntryRootRole::EfiBootSession,
            },
            ProgramEntryArgument {
                requirement_parameter: 1,
                role: ProgramStorageEntryRootRole::EfiSystemTable,
            },
        ];
        match self {
            Self::LinuxX64 | Self::LinuxArm64 => {
                let (boundary_schema, requirement) = if matches!(self, Self::LinuxX64) {
                    (
                        "targets::linux_x86_64::LinuxX86_64CliApplication",
                        "targets::linux_x86_64::LinuxX86_64CliEntry::enter",
                    )
                } else {
                    (
                        "targets::linux_arm64::LinuxArm64CliApplication",
                        "targets::linux_arm64::LinuxArm64CliEntry::enter",
                    )
                };
                Some(ProgramEntrySlotDeclaration {
                    slot_name: "CliEntry",
                    schema: ProgramEntrySchema::LinuxCliApplication,
                    semantic_arrival_requirement: requirement,
                    boundary_schema: Some(boundary_schema),
                    visible_parameters: &[ProgramEntryArgument {
                        requirement_parameter: 0,
                        role: ProgramStorageEntryRootRole::ProcessArguments,
                    }],
                    ..self.program_entry_slot()
                })
            }
            Self::UefiX64 => Some(ProgramEntrySlotDeclaration {
                owner: Self::UefiX64,
                slot_name: "PhysicalEntry",
                schema: ProgramEntrySchema::UefiPhysicalImage,
                semantic_arrival_requirement: "targets::uefi_x86_64::UefiDirectPhysicalEntry::enter",
                physical_arrival_requirement: Some(
                    "targets::uefi_x86_64::UefiDirectPhysicalEntry::enter",
                ),
                physical_contract_package: Some(ProgramEntryPhysicalContractPackage::UefiX64),
                boundary_schema: Some("targets::uefi_x86_64::UefiPhysicalImage"),
                physical_calling_convention: Some(ProgramEntryCallingConvention::MicrosoftX64),
                semantic_calling_convention: Some(ProgramEntryCallingConvention::MicrosoftX64),
                visible_parameters: UEFI_PHYSICAL_ARGUMENTS,
            }),
            Self::MacosArm64
            | Self::MacosX64
            | Self::IosArm64
            | Self::IosArm64Simulator
            | Self::WindowsX64
            | Self::WindowsArm64
            | Self::CrossPlatformCli
            | Self::LocalUnchecked
            | Self::AlphaBootstrap
            | Self::Wasm32Wasi
            | Self::Wasm32Freestanding
            | Self::Wasm32WasiP2
            | Self::Wasm64Wasi
            | Self::Wasm64Freestanding
            | Self::LinuxRiscv64 => None,
        }
    }

    pub fn entry_slots(self) -> Vec<ProgramEntrySlotDeclaration> {
        let mut slots = vec![self.program_entry_slot()];
        if let Some(alternate) = self.alternate_entry_slot() {
            slots.push(alternate);
        }
        slots
    }

    pub fn recognizes_entry_slot(self, slot: ProgramEntrySlotDeclaration) -> bool {
        slot == self.program_entry_slot() || self.alternate_entry_slot() == Some(slot)
    }

    pub fn entry_slot_for_boundary_schema(
        self,
        boundary_schema: &str,
    ) -> Option<ProgramEntrySlotDeclaration> {
        let primary = self.program_entry_slot();
        if primary.boundary_schema == Some(boundary_schema) {
            return Some(primary);
        }
        self.alternate_entry_slot()
            .filter(|slot| slot.boundary_schema == Some(boundary_schema))
    }

    #[cfg(test)]
    pub fn required_root_slots(
        self,
    ) -> impl ExactSizeIterator<Item = TargetRequiredRootSlotDeclaration> {
        self.entry_slots()
            .into_iter()
            .map(TargetRequiredRootSlotDeclaration::ProgramEntry)
    }

    pub fn required_root_slot(self, slot_name: &str) -> Option<TargetRequiredRootSlotDeclaration> {
        let primary = self.program_entry_slot();
        if primary.slot_name == slot_name {
            return Some(TargetRequiredRootSlotDeclaration::ProgramEntry(primary));
        }
        self.alternate_entry_slot()
            .filter(|slot| slot.slot_name == slot_name)
            .map(TargetRequiredRootSlotDeclaration::ProgramEntry)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativeTarget {
    pub architecture: Architecture,
    pub object_format: ObjectFormat,
    pub pointer_size: usize,
    pub pointer_alignment: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetWireIdentityError {
    UnknownArchitecture(u8),
    UnknownObjectFormat(u8),
    LayoutOverflow,
    InvalidAlphaTarget,
    InvalidRiscvTarget,
}

/// The smallest initial-thread stack reserve a Windows executable declares.
pub const WINDOWS_LOADER_STACK_RESERVE_BYTES: u64 = 0x10_0000;

/// The minimum shadow stack reserve for WebAssembly linear-memory targets (1 MiB = 16 pages).
pub const WASM_SHADOW_STACK_RESERVE_BYTES: u64 = 0x10_0000;

/// The default initial-thread stack limit on Linux and macOS (8 MiB).
pub const POSIX_LOADER_STACK_LIMIT_BYTES: u64 = 8 * 0x10_0000;

/// The default initial-thread stack limit on iOS (1 MiB per Apple's Threading Programming Guide).
pub const IOS_LOADER_STACK_LIMIT_BYTES: u64 = 0x10_0000;

/// Bytes of a loader stack kept for the loader's own frames, the entry
/// adapter, guard pages and host imports' frames, none of which the checked
/// Omega frames account for.
pub const LOADER_STACK_HEADROOM_BYTES: u64 = 64 * 1024;

impl NativeTarget {
    /// The six native targets in the hosted release matrix.
    pub const fn hosted_targets() -> [Self; 6] {
        [
            Self::linux_x64(),
            Self::linux_arm64(),
            Self::macos_arm64(),
            Self::macos_x64(),
            Self::windows_x64(),
            Self::windows_arm64(),
        ]
    }

    /// Virtual memory page granule (in bytes) used for stack guard probing on
    /// this native target, or `None` for non-native targets / invalid pairs.
    pub const fn stack_commit_granule_bytes(self) -> Option<u64> {
        match (self.architecture, self.object_format) {
            (Architecture::Alpha, _) | (_, ObjectFormat::AlphaTape) => None,
            (
                Architecture::X86_64,
                ObjectFormat::Elf | ObjectFormat::MachO | ObjectFormat::Coff,
            )
            | (Architecture::Aarch64, ObjectFormat::Elf | ObjectFormat::Coff)
            | (Architecture::Riscv64, ObjectFormat::Elf) => Some(4_096),
            (Architecture::Riscv64, _) => None,
            (Architecture::Aarch64, ObjectFormat::MachO) => Some(16_384),
            (
                Architecture::X86_64 | Architecture::Aarch64,
                ObjectFormat::WasmModule | ObjectFormat::WasmComponent,
            )
            | (
                Architecture::Wasm32 | Architecture::Wasm64,
                ObjectFormat::Elf
                | ObjectFormat::MachO
                | ObjectFormat::Coff
                | ObjectFormat::WasmModule
                | ObjectFormat::WasmComponent,
            ) => None,
        }
    }

    /// Hardware stack misalignment residue (in bytes modulo 16) observed at
    /// function entry after an ordinary call instruction: `8` on x86-64 (`call`
    /// pushes an 8-byte return address), `0` on AArch64 (`bl` writes `x30`
    /// without adjusting `sp`) and RV64 (`jal` writes `ra`), and `None` on
    /// non-native or mismatched targets.
    pub const fn call_entry_stack_residue_bytes(self) -> Option<u32> {
        match (self.architecture, self.object_format) {
            (Architecture::Alpha, _) | (_, ObjectFormat::AlphaTape) => None,
            (
                Architecture::X86_64,
                ObjectFormat::Elf | ObjectFormat::MachO | ObjectFormat::Coff,
            ) => Some(8),
            (
                Architecture::Aarch64,
                ObjectFormat::Elf | ObjectFormat::MachO | ObjectFormat::Coff,
            )
            | (Architecture::Riscv64, ObjectFormat::Elf) => Some(0),
            (Architecture::Riscv64, _) => None,
            (
                Architecture::X86_64 | Architecture::Aarch64,
                ObjectFormat::WasmModule | ObjectFormat::WasmComponent,
            )
            | (
                Architecture::Wasm32 | Architecture::Wasm64,
                ObjectFormat::Elf
                | ObjectFormat::MachO
                | ObjectFormat::Coff
                | ObjectFormat::WasmModule
                | ObjectFormat::WasmComponent,
            ) => None,
        }
    }

    /// ELF arrival uses the default limit. PE, Mach-O and Wasm can
    /// declare larger reserves in the image, rounded up with headroom.
    pub fn loader_stack_supply_bytes(&self, frame_bytes: u64) -> Option<u64> {
        let minimum = match self.object_format {
            ObjectFormat::AlphaTape => return None,
            ObjectFormat::Elf => return Some(POSIX_LOADER_STACK_LIMIT_BYTES),
            ObjectFormat::MachO => POSIX_LOADER_STACK_LIMIT_BYTES,
            ObjectFormat::Coff => WINDOWS_LOADER_STACK_RESERVE_BYTES,
            ObjectFormat::WasmModule | ObjectFormat::WasmComponent => {
                WASM_SHADOW_STACK_RESERVE_BYTES
            }
        };
        frame_bytes
            .checked_add(LOADER_STACK_HEADROOM_BYTES)?
            .checked_next_multiple_of(LOADER_STACK_HEADROOM_BYTES)
            .map(|bytes| bytes.max(minimum))
    }

    /// LC_MAIN uses zero to retain the native main-thread default (8 MiB on macOS, 1 MiB on iOS).
    pub fn macho_stack_size(&self, frame_bytes: u64) -> Option<u64> {
        self.macho_stack_size_for_platform(frame_bytes, MachoPlatform::Macos)
    }

    /// LC_MAIN stack size for a specific Darwin platform. On iOS, the OS hard
    /// main-thread stack limit is 1 MiB (`IOS_LOADER_STACK_LIMIT_BYTES`);
    /// fail closed (`None`) when `frame_bytes + headroom` exceeds 1 MiB.
    pub fn macho_stack_size_for_platform(
        &self,
        frame_bytes: u64,
        platform: MachoPlatform,
    ) -> Option<u64> {
        if self.object_format != ObjectFormat::MachO {
            return None;
        }
        if platform.is_ios() {
            let needed = frame_bytes.checked_add(LOADER_STACK_HEADROOM_BYTES)?;
            return (needed <= IOS_LOADER_STACK_LIMIT_BYTES).then_some(0);
        }
        let default_limit = POSIX_LOADER_STACK_LIMIT_BYTES;
        let supply = frame_bytes
            .checked_add(LOADER_STACK_HEADROOM_BYTES)?
            .checked_next_multiple_of(LOADER_STACK_HEADROOM_BYTES)?
            .max(default_limit);
        (supply <= i64::MAX as u64).then_some(if supply == default_limit { 0 } else { supply })
    }

    pub fn identity_bytes(&self) -> [u8; 18] {
        let mut bytes = [0u8; 18];
        bytes[0] = match self.architecture {
            Architecture::Aarch64 => 0,
            Architecture::X86_64 => 1,
            Architecture::Wasm32 => 2,
            Architecture::Wasm64 => 3,
            Architecture::Alpha => 4,
            Architecture::Riscv64 => 5,
        };
        bytes[1] = match self.object_format {
            ObjectFormat::Elf => 0,
            ObjectFormat::MachO => 1,
            ObjectFormat::Coff => 2,
            ObjectFormat::WasmModule => 3,
            ObjectFormat::WasmComponent => 4,
            ObjectFormat::AlphaTape => 5,
        };
        crate::codec_bytes::patch_encoded(&mut bytes, 2, (self.pointer_size as u64).to_le_bytes());
        crate::codec_bytes::patch_encoded(
            &mut bytes,
            10,
            (self.pointer_alignment as u64).to_le_bytes(),
        );
        bytes
    }

    // Unlike `identity_bytes` (0-based tags for internal hashing), wire tags
    // start at 1 so an all-zero buffer rejects as `UnknownArchitecture(0)`.
    pub fn wire_identity_bytes(&self) -> [u8; 18] {
        let mut bytes = [0u8; 18];
        bytes[0] = match self.architecture {
            Architecture::Aarch64 => 1,
            Architecture::X86_64 => 2,
            Architecture::Wasm32 => 3,
            Architecture::Wasm64 => 4,
            Architecture::Alpha => 5,
            Architecture::Riscv64 => 6,
        };
        bytes[1] = match self.object_format {
            ObjectFormat::Elf => 1,
            ObjectFormat::MachO => 2,
            ObjectFormat::Coff => 3,
            ObjectFormat::WasmModule => 4,
            ObjectFormat::WasmComponent => 5,
            ObjectFormat::AlphaTape => 6,
        };
        crate::codec_bytes::patch_encoded(&mut bytes, 2, (self.pointer_size as u64).to_le_bytes());
        crate::codec_bytes::patch_encoded(
            &mut bytes,
            10,
            (self.pointer_alignment as u64).to_le_bytes(),
        );
        bytes
    }

    #[cfg(test)]
    pub fn from_wire_identity_bytes(encoded: &[u8; 18]) -> Result<Self, TargetWireIdentityError> {
        let architecture = match encoded[0] {
            1 => Architecture::Aarch64,
            2 => Architecture::X86_64,
            3 => Architecture::Wasm32,
            4 => Architecture::Wasm64,
            5 => Architecture::Alpha,
            6 => Architecture::Riscv64,
            tag => return Err(TargetWireIdentityError::UnknownArchitecture(tag)),
        };
        let object_format = match encoded[1] {
            1 => ObjectFormat::Elf,
            2 => ObjectFormat::MachO,
            3 => ObjectFormat::Coff,
            4 => ObjectFormat::WasmModule,
            5 => ObjectFormat::WasmComponent,
            6 => ObjectFormat::AlphaTape,
            tag => return Err(TargetWireIdentityError::UnknownObjectFormat(tag)),
        };
        let pointer_size = usize::try_from(u64::from_le_bytes(
            encoded[2..10].try_into().expect("a 64-bit pointer field"),
        ))
        .map_err(|_| TargetWireIdentityError::LayoutOverflow)?;
        let pointer_alignment = usize::try_from(u64::from_le_bytes(
            encoded[10..18].try_into().expect("a 64-bit pointer field"),
        ))
        .map_err(|_| TargetWireIdentityError::LayoutOverflow)?;
        let target = Self {
            architecture,
            object_format,
            pointer_size,
            pointer_alignment,
        };
        if (architecture == Architecture::Alpha || object_format == ObjectFormat::AlphaTape)
            && target != Self::alpha_bootstrap()
        {
            return Err(TargetWireIdentityError::InvalidAlphaTarget);
        }
        if architecture == Architecture::Riscv64 && target != Self::linux_riscv64() {
            return Err(TargetWireIdentityError::InvalidRiscvTarget);
        }
        Ok(target)
    }

    pub fn encode_identity(&self, hasher: &mut wire::crypto::blake3::Hasher) {
        hasher.update(&self.identity_bytes());
    }

    pub fn host() -> Self {
        Self {
            architecture: host_architecture(),
            object_format: host_object_format(),
            pointer_size: std::mem::size_of::<usize>(),
            pointer_alignment: std::mem::align_of::<usize>(),
        }
    }

    pub fn host_if_supported() -> Option<Self> {
        TargetProfile::host_if_supported().map(|profile| profile.native_target())
    }

    pub fn from_omega_target_name(target_name: Option<&str>) -> Result<Self, Diagnostic> {
        match target_name {
            None => Self::host_if_supported().ok_or_else(|| {
                Diagnostic::error(
                    "no target profile named and this host has no catalogued Omega \
                     deployment profile; name an exact target profile explicitly"
                        .to_owned(),
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProfileInvalid)
            }),
            Some(target_name) => {
                Ok(TargetProfile::from_omega_target_name(Some(target_name))?.native_target())
            }
        }
    }

    pub const fn linux_arm64() -> Self {
        Self {
            architecture: Architecture::Aarch64,
            object_format: ObjectFormat::Elf,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn linux_riscv64() -> Self {
        Self {
            architecture: Architecture::Riscv64,
            object_format: ObjectFormat::Elf,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn linux_x64() -> Self {
        Self {
            architecture: Architecture::X86_64,
            object_format: ObjectFormat::Elf,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn macos_arm64() -> Self {
        Self {
            architecture: Architecture::Aarch64,
            object_format: ObjectFormat::MachO,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn macos_x64() -> Self {
        Self {
            architecture: Architecture::X86_64,
            object_format: ObjectFormat::MachO,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn ios_arm64() -> Self {
        Self {
            architecture: Architecture::Aarch64,
            object_format: ObjectFormat::MachO,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn ios_arm64_simulator() -> Self {
        Self {
            architecture: Architecture::Aarch64,
            object_format: ObjectFormat::MachO,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn windows_x64() -> Self {
        Self {
            architecture: Architecture::X86_64,
            object_format: ObjectFormat::Coff,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    /// Windows on AArch64 places values like AAPCS64 and reserves x18 for
    /// the thread environment block, as Darwin does.
    pub const fn windows_arm64() -> Self {
        Self {
            architecture: Architecture::Aarch64,
            object_format: ObjectFormat::Coff,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn uefi_x64() -> Self {
        Self {
            architecture: Architecture::X86_64,
            object_format: ObjectFormat::Coff,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn alpha_bootstrap() -> Self {
        Self {
            architecture: Architecture::Alpha,
            object_format: ObjectFormat::AlphaTape,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn wasm32_wasi() -> Self {
        Self {
            architecture: Architecture::Wasm32,
            object_format: ObjectFormat::WasmModule,
            pointer_size: 4,
            pointer_alignment: 4,
        }
    }

    pub const fn wasm32_freestanding() -> Self {
        Self {
            architecture: Architecture::Wasm32,
            object_format: ObjectFormat::WasmModule,
            pointer_size: 4,
            pointer_alignment: 4,
        }
    }

    pub const fn wasm32_wasi_p2() -> Self {
        Self {
            architecture: Architecture::Wasm32,
            object_format: ObjectFormat::WasmComponent,
            pointer_size: 4,
            pointer_alignment: 4,
        }
    }

    pub const fn wasm64_wasi() -> Self {
        Self {
            architecture: Architecture::Wasm64,
            object_format: ObjectFormat::WasmModule,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }

    pub const fn wasm64_freestanding() -> Self {
        Self {
            architecture: Architecture::Wasm64,
            object_format: ObjectFormat::WasmModule,
            pointer_size: 8,
            pointer_alignment: 8,
        }
    }
}

fn host_architecture() -> Architecture {
    if cfg!(target_arch = "aarch64") {
        Architecture::Aarch64
    } else if cfg!(target_arch = "x86_64") {
        Architecture::X86_64
    } else {
        panic!("unsupported host architecture for Omega native planning")
    }
}

fn host_object_format() -> ObjectFormat {
    if cfg!(target_os = "macos") {
        ObjectFormat::MachO
    } else if cfg!(target_os = "windows") {
        ObjectFormat::Coff
    } else {
        ObjectFormat::Elf
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Architecture, HostedIntrinsicBundle, NativeTarget, ObjectFormat, ProgramEntryArgument,
        ProgramEntryPhysicalContractPackage, ProgramEntrySchema, ProgramStorageEntryRootRole,
        TargetProfile, TargetRequiredRootSlotDeclaration, TargetWireIdentityError,
    };

    macro_rules! eq {
        ($left:expr => $right:expr) => {
            assert_eq!($left, $right);
        };
    }

    #[test]
    fn hosted_intrinsic_bundles_round_trip_through_their_target_names() {
        for bundle in HostedIntrinsicBundle::ALL {
            let name = bundle.target_name();
            assert_eq!(HostedIntrinsicBundle::from_target_name(name), Some(bundle));
            assert_eq!(
                TargetProfile::from_canonical_target_name(name).ok(),
                Some(bundle.target_profile())
            );
            assert_eq!(
                HostedIntrinsicBundle::from_native_target(bundle.target_profile().native_target()),
                Some(bundle)
            );
        }
        assert_eq!(
            HostedIntrinsicBundle::from_native_target(NativeTarget {
                architecture: Architecture::Riscv64,
                object_format: ObjectFormat::Elf,
                pointer_size: 4,
                pointer_alignment: 4,
            }),
            None
        );
        assert_eq!(
            HostedIntrinsicBundle::from_native_target(NativeTarget::windows_x64()),
            None
        );
    }

    #[test]
    fn bundled_but_unadmitted_targets_select_no_hosted_intrinsic_bundle() {
        for unadmitted in [TargetProfile::WindowsX64, TargetProfile::UefiX64] {
            assert_eq!(
                HostedIntrinsicBundle::from_target_name(unadmitted.target_name()),
                None,
                "{unadmitted:?} must not be admitted by spelling alone"
            );
        }
        eq!(HostedIntrinsicBundle::from_target_name("linux-x86_64") => None);
    }

    #[test]
    fn hosted_program_entry_slot_hides_physical_storage_roots() {
        let slot = TargetProfile::WindowsX64.program_entry_slot();
        assert_eq!(slot.owner, TargetProfile::WindowsX64);
        assert_eq!(slot.slot_name, "ProgramEntry");
        assert_eq!(slot.schema, ProgramEntrySchema::HostedApplication);
        eq!(slot.semantic_arrival_requirement => "HostedProgramEntry::enter");
        assert_eq!(
            slot.boundary_schema,
            Some("targets::windows_x86_64::WindowsX86_64Application")
        );
        eq!(slot.physical_arrival_requirement => Some("targets::windows_x86_64::WindowsProcessEntry::enter"));
        assert_eq!(
            slot.physical_contract_package,
            Some(ProgramEntryPhysicalContractPackage::WindowsX64)
        );
        let physical_package = slot
            .physical_contract_package
            .expect("Windows x86-64 must select its closed physical-contract package");
        assert_eq!(
            physical_package.manifest_identity(),
            "omega::language::system::targets::windows_x86_64::entry"
        );
        eq!(physical_package.package_relative_source() => "entry/platforms/windows/x86_64/entry.omg");
        assert_eq!(physical_package.contract_name(), "Windows x86-64");
        assert_eq!(
            slot.physical_calling_convention,
            Some(super::ProgramEntryCallingConvention::MicrosoftX64)
        );
        assert_eq!(
            slot.semantic_calling_convention,
            Some(super::ProgramEntryCallingConvention::MicrosoftX64)
        );
        assert!(slot.visible_parameters.is_empty());
    }

    #[test]
    fn windows_arm64_profile_enters_an_aapcs64_pe_program() {
        let profile = TargetProfile::WindowsArm64;
        eq!(TargetProfile::from_omega_target_name(Some("windows_arm64")).unwrap() => profile);
        eq!(TargetProfile::from_build_case_name("WindowsArm64") => Some(profile));
        eq!(profile.identity().as_str() => "omega.target-profile.v1:windows_arm64");
        assert!(profile.imports_through_pe());
        assert_eq!(profile.native_target(), NativeTarget::windows_arm64());
        assert_eq!(
            (
                profile.native_target().architecture,
                profile.native_target().object_format
            ),
            (Architecture::Aarch64, ObjectFormat::Coff)
        );
        let slot = profile.program_entry_slot();
        assert_eq!(slot.schema, ProgramEntrySchema::HostedApplication);
        assert!(slot.visible_parameters.is_empty());
        eq!(slot.boundary_schema => Some("targets::windows_arm64::WindowsArm64Application"));
        eq!(slot.physical_arrival_requirement => Some("targets::windows_arm64::WindowsArm64ProcessEntry::enter"));
        let package = slot
            .physical_contract_package
            .expect("closed entry package");
        eq!(package => ProgramEntryPhysicalContractPackage::WindowsArm64);
        eq!(package.package_relative_source() => "entry/platforms/windows/arm64/entry.omg");
        eq!(slot.physical_calling_convention => Some(super::ProgramEntryCallingConvention::Aapcs64));
        eq!(slot.semantic_calling_convention => Some(super::ProgramEntryCallingConvention::Aapcs64));
        let tags = TargetProfile::ALL.map(TargetProfile::identity_tag);
        for (index, tag) in tags.iter().enumerate() {
            assert!(
                !tags[index + 1..].contains(tag),
                "profile tags must stay distinct"
            );
        }
    }

    #[test]
    fn uefi_program_entry_slot_exposes_exact_storage_root_shape() {
        let slot = TargetProfile::UefiX64.program_entry_slot();
        assert_eq!(slot.schema, ProgramEntrySchema::ProgramStorageApplication);
        assert_eq!(
            slot.boundary_schema,
            Some("targets::uefi_x86_64::UefiApplication")
        );
        eq!(slot.physical_arrival_requirement => Some("targets::uefi_x86_64::UefiPhysicalEntry::enter"));
        eq!(slot.physical_contract_package => Some(ProgramEntryPhysicalContractPackage::UefiX64));
        let physical_package = slot
            .physical_contract_package
            .expect("UEFI must select its closed physical-contract package");
        assert_eq!(
            physical_package.manifest_identity(),
            "omega::language::system::targets::uefi_x86_64::entry"
        );
        eq!(physical_package.package_relative_source() => "entry/platforms/uefi/x86_64/entry.omg");
        assert_eq!(
            slot.physical_calling_convention,
            Some(super::ProgramEntryCallingConvention::MicrosoftX64)
        );
        assert_eq!(
            slot.semantic_calling_convention,
            Some(super::ProgramEntryCallingConvention::MicrosoftX64)
        );
        assert_eq!(
            slot.visible_parameters,
            [
                ProgramEntryArgument {
                    requirement_parameter: 0,
                    role: ProgramStorageEntryRootRole::Image
                },
                ProgramEntryArgument {
                    requirement_parameter: 1,
                    role: ProgramStorageEntryRootRole::InitialStorage
                },
            ]
        );
    }

    #[test]
    fn retired_cli_aliases_reject_at_every_name_boundary() {
        for (retired, canonical, profile, identity) in [
            (
                "linux_x64",
                "linux_x86_64",
                TargetProfile::LinuxX64,
                "omega.target-profile.v1:linux_x86_64",
            ),
            (
                "windows_x64",
                "windows_x86_64",
                TargetProfile::WindowsX64,
                "omega.target-profile.v1:windows_x86_64",
            ),
            (
                "uefi_x64",
                "uefi_x86_64",
                TargetProfile::UefiX64,
                "omega.target-profile.v1:uefi_x86_64",
            ),
        ] {
            let diagnostic = TargetProfile::from_omega_target_name(Some(retired))
                .expect_err("retired CLI alias must reject at the request boundary");
            assert!(
                diagnostic
                    .message
                    .contains(&format!("unknown target profile `{retired}`")),
                "{diagnostic:?}"
            );
            assert!(
                TargetProfile::from_canonical_target_name(retired).is_err(),
                "{retired} must stay unknown below the request boundary"
            );
            eq!(TargetProfile::from_omega_target_name(Some(canonical)).unwrap() => profile);
            assert_eq!(profile.target_name(), canonical);
            assert_eq!(profile.identity().as_str(), identity);
            eq!(TargetProfile::from_root_slot_owner(canonical).unwrap() => profile);
            assert!(TargetProfile::from_root_slot_owner(retired).is_err());
        }
    }

    #[test]
    fn required_root_catalog_is_complete_ordered_and_target_owned() {
        for profile in TargetProfile::ALL {
            let slots = profile.required_root_slots().collect::<Vec<_>>();
            let expected_len = if matches!(
                profile,
                TargetProfile::UefiX64 | TargetProfile::LinuxX64 | TargetProfile::LinuxArm64
            ) {
                2
            } else {
                1
            };
            assert_eq!(slots.len(), expected_len);
            let TargetRequiredRootSlotDeclaration::ProgramEntry(slot) = slots[0];
            assert_eq!(slot, profile.program_entry_slot());
            assert_eq!(slot.owner, profile);
            eq!(profile.required_root_slot("ProgramEntry") => Some(slot.into()));
            let alternate = match profile {
                TargetProfile::UefiX64 => Some("PhysicalEntry"),
                TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => Some("CliEntry"),
                TargetProfile::MacosArm64
                | TargetProfile::MacosX64
                | TargetProfile::WindowsX64
                | TargetProfile::WindowsArm64
                | TargetProfile::CrossPlatformCli
                | TargetProfile::LocalUnchecked
                | TargetProfile::AlphaBootstrap
                | TargetProfile::Wasm32Wasi
                | TargetProfile::Wasm32Freestanding
                | TargetProfile::Wasm32WasiP2
                | TargetProfile::Wasm64Wasi
                | TargetProfile::Wasm64Freestanding
                | TargetProfile::LinuxRiscv64
                | TargetProfile::IosArm64
                | TargetProfile::IosArm64Simulator => None,
            };
            if let Some(name) = alternate {
                let entry = profile.alternate_entry_slot().unwrap();
                assert_eq!(slots[1], entry.into());
                assert_eq!(profile.required_root_slot(name), Some(entry.into()));
                let path = format!("{}::{name}", profile.root_slot_owner_name());
                assert_eq!(crate::ProgramEntrySlots::resolve(&path).unwrap(), entry);
            }
            assert_eq!(profile.required_root_slot("NotDeclared"), None);
        }
    }

    #[test]
    fn build_target_cases_round_trip_every_exact_profile() {
        for profile in TargetProfile::ALL {
            eq!(TargetProfile::from_build_case_name(profile.build_case_name()) => Some(profile));
        }
        assert_eq!(TargetProfile::from_build_case_name("Host"), None);
        assert_eq!(TargetProfile::from_build_case_name("WindowsX64"), None);
    }

    #[test]
    fn linux_riscv64_is_an_explicit_static_lp64d_target() {
        let profile = TargetProfile::from_omega_target_name(Some("linux_riscv64")).unwrap();
        assert_eq!(profile, TargetProfile::LinuxRiscv64);
        assert_eq!(profile.identity_tag(), 16);
        assert_eq!(crate::target_profile_baseline_features(profile), None);
        assert!(matches!(
            profile.canonical_float_realization("F64::divide_toward_zero"),
            Some(crate::CanonicalFloatRealization::CatalogIntrinsic { .. })
        ));
        assert_eq!(profile.address_model().unwrap().bits(), Some(64));
        assert_eq!(
            profile.platform_family(),
            super::TargetPlatformFamily::Linux
        );
        assert!(
            profile
                .standalone_application_metadata()
                .elf_interpreter
                .is_none()
        );
        let target = profile.native_realization().unwrap();
        assert_eq!(target, NativeTarget::linux_riscv64());
        assert!(!NativeTarget::hosted_targets().contains(&target));
        assert_eq!(target.call_entry_stack_residue_bytes(), Some(0));
        let mut encoded = target.wire_identity_bytes();
        assert_eq!(NativeTarget::from_wire_identity_bytes(&encoded), Ok(target));
        encoded[1] = NativeTarget::macos_arm64().wire_identity_bytes()[1];
        assert_eq!(
            NativeTarget::from_wire_identity_bytes(&encoded),
            Err(TargetWireIdentityError::InvalidRiscvTarget)
        );
        let entry = crate::ProgramEntrySlots::resolve("linux_riscv64::ProgramEntry").unwrap();
        assert_eq!(
            entry.physical_calling_convention,
            Some(super::ProgramEntryCallingConvention::RiscvLp64d)
        );
    }

    #[test]
    fn alpha_bootstrap_is_an_ordinary_recognized_profile() {
        let profile = TargetProfile::AlphaBootstrap;

        eq!(TargetProfile::from_root_slot_owner("alpha_bootstrap").unwrap() => profile);
        eq!(TargetProfile::from_omega_target_name(Some("alpha_bootstrap")).unwrap() => profile);
        eq!(TargetProfile::from_canonical_target_name("alpha_bootstrap").unwrap() => profile);
        assert_eq!(profile.target_name(), "alpha_bootstrap");
        assert_eq!(profile.root_slot_owner_name(), "alpha_bootstrap");
        eq!(profile.identity().as_str() => "omega.target-profile.v1:alpha_bootstrap");
        assert_eq!(profile.build_case_name(), "AlphaBootstrap");
        assert_eq!(
            profile.platform_family(),
            super::TargetPlatformFamily::Alpha
        );

        let slot = profile.program_entry_slot();
        assert_eq!(slot.owner, profile);
        assert_eq!(slot.slot_name, "ProgramEntry");
        assert_eq!(slot.schema, ProgramEntrySchema::HostedApplication);
        assert!(slot.visible_parameters.is_empty());
        assert_eq!(
            slot.physical_contract_package,
            Some(ProgramEntryPhysicalContractPackage::AlphaBootstrap)
        );
        eq!(slot.semantic_arrival_requirement => "HostedProgramEntry::enter");
        assert_eq!(
            profile
                .required_root_slot("ProgramEntry")
                .map(|slot| slot.slot_name()),
            Some("ProgramEntry")
        );
    }

    #[test]
    fn alpha_bootstrap_selects_the_tape_machine() {
        let target = NativeTarget::from_omega_target_name(Some("alpha_bootstrap")).unwrap();
        assert_eq!(target, NativeTarget::alpha_bootstrap());
        assert_eq!(target.architecture, Architecture::Alpha);
        assert_eq!(target.object_format, ObjectFormat::AlphaTape);
        assert_eq!(&target.wire_identity_bytes()[..2], &[5, 6]);
        assert_eq!(
            NativeTarget::from_wire_identity_bytes(&target.wire_identity_bytes()).unwrap(),
            target
        );

        for (field, value) in [(0, 1), (1, 1), (2, 4), (10, 4)] {
            let mut malformed = target.wire_identity_bytes();
            malformed[field] = value;
            assert_eq!(
                NativeTarget::from_wire_identity_bytes(&malformed),
                Err(TargetWireIdentityError::InvalidAlphaTarget)
            );
        }

        for unknown in [
            "alpha",
            "alpha-bootstrap",
            "alpha_bootstrap_",
            "alpha_bootstrap::ProgramEntry",
        ] {
            assert!(
                TargetProfile::from_root_slot_owner(unknown).is_err(),
                "{unknown} must stay an unknown target profile"
            );
            assert!(
                TargetProfile::from_omega_target_name(Some(unknown)).is_err(),
                "{unknown} must stay an unknown target profile"
            );
        }
    }

    #[test]
    fn macos_x64_profile_catalogues_the_intel_macos_host() {
        let profile = TargetProfile::MacosX64;
        eq!(TargetProfile::ALL.iter().position(|candidate_profile| *candidate_profile == profile) => Some(3));
        eq!(TargetProfile::from_omega_target_name(Some("macos_x86_64")).unwrap() => profile);
        eq!(TargetProfile::from_canonical_target_name("macos_x86_64").unwrap() => profile);
        eq!(TargetProfile::from_root_slot_owner("macos_x86_64").unwrap() => profile);
        eq!(TargetProfile::from_build_case_name("MacosX86_64") => Some(profile));
        assert_eq!(profile.target_name(), "macos_x86_64");
        assert_eq!(profile.root_slot_owner_name(), "macos_x86_64");
        eq!(profile.identity().as_str() => "omega.target-profile.v1:macos_x86_64");
        assert_eq!(profile.build_case_name(), "MacosX86_64");

        let native = profile.native_target();
        assert_eq!(native.architecture, super::Architecture::X86_64);
        assert_eq!(native.object_format, super::ObjectFormat::MachO);
        assert_eq!(native.pointer_size, 8);
        assert_eq!(native.pointer_alignment, 8);
        assert_eq!(profile.native_realization(), Some(native));

        let slot = profile.program_entry_slot();
        assert_eq!(slot.owner, profile);
        assert_eq!(slot.slot_name, "ProgramEntry");
        assert_eq!(slot.schema, ProgramEntrySchema::HostedApplication);
        assert!(slot.visible_parameters.is_empty());
        assert_eq!(
            slot.boundary_schema,
            Some("targets::macos_x86_64::MacosX64Application")
        );
        eq!(slot.physical_arrival_requirement => Some("targets::macos_x86_64::MacosX64PhysicalEntry::enter"));
        eq!(slot.physical_contract_package => Some(ProgramEntryPhysicalContractPackage::MacosX64));
        let physical_package = slot
            .physical_contract_package
            .expect("macOS x86-64 must select its closed physical-contract package");
        assert_eq!(
            physical_package.manifest_identity(),
            "omega::language::system::targets::macos_x86_64::entry"
        );
        eq!(physical_package.package_relative_source() => "entry/platforms/darwin/x86_64/entry.omg");
        assert_eq!(physical_package.contract_name(), "macOS x86-64");
        assert_eq!(
            slot.physical_calling_convention,
            Some(super::ProgramEntryCallingConvention::SystemVAMD64)
        );
        assert_eq!(
            slot.semantic_calling_convention,
            Some(super::ProgramEntryCallingConvention::SystemVAMD64)
        );
        eq!(slot.semantic_arrival_requirement => "HostedProgramEntry::enter");
        assert_eq!(
            profile
                .required_root_slot("ProgramEntry")
                .map(|slot| slot.slot_name()),
            Some("ProgramEntry")
        );
    }

    #[test]
    fn omitted_target_name_resolves_through_the_catalogued_host_profile() {
        let resolved = NativeTarget::from_omega_target_name(None);
        match TargetProfile::host_if_supported() {
            Some(profile) => {
                let target = resolved.expect("catalogued host must resolve");
                assert_eq!(target, profile.native_target());
                assert_eq!(target, NativeTarget::host());
                assert_eq!(NativeTarget::host_if_supported(), Some(target));
            }
            None => {
                assert_eq!(NativeTarget::host_if_supported(), None);
                let diagnostic = resolved.expect_err("uncatalogued host must refuse");
                assert!(
                    diagnostic
                        .to_string()
                        .contains("no catalogued Omega deployment profile")
                );
            }
        }
    }

    #[test]
    fn wire_identity_round_trips_through_its_single_table() {
        for target in [
            NativeTarget::linux_arm64(),
            NativeTarget::macos_arm64(),
            NativeTarget::linux_x64(),
            NativeTarget::macos_x64(),
            NativeTarget::windows_x64(),
            NativeTarget::windows_arm64(),
            NativeTarget::uefi_x64(),
            NativeTarget::wasm32_wasi(),
            NativeTarget::wasm32_freestanding(),
            NativeTarget::wasm32_wasi_p2(),
            NativeTarget::wasm64_wasi(),
            NativeTarget::wasm64_freestanding(),
            NativeTarget {
                architecture: Architecture::Aarch64,
                object_format: ObjectFormat::Elf,
                pointer_size: 8,
                pointer_alignment: 4,
            },
        ] {
            assert_eq!(
                NativeTarget::from_wire_identity_bytes(&target.wire_identity_bytes()),
                Ok(target)
            );
        }
        assert_eq!(
            NativeTarget::wasm32_wasi().loader_stack_supply_bytes(0),
            Some(super::WASM_SHADOW_STACK_RESERVE_BYTES)
        );
        assert_eq!(
            TargetProfile::Wasm32Wasi
                .address_model()
                .and_then(|model| model.bits()),
            Some(32)
        );
        assert_eq!(
            TargetProfile::Wasm64Wasi
                .address_model()
                .and_then(|model| model.bits()),
            Some(64)
        );
        assert!(
            TargetProfile::Wasm32Wasi
                .admit_address_representation()
                .is_ok()
        );
        assert_eq!(
            NativeTarget::from_wire_identity_bytes(&[
                9, 1, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
            ]),
            Err(TargetWireIdentityError::UnknownArchitecture(9))
        );
        assert_eq!(
            NativeTarget::from_wire_identity_bytes(&[
                1, 9, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
            ]),
            Err(TargetWireIdentityError::UnknownObjectFormat(9))
        );
        assert_eq!(
            NativeTarget::from_wire_identity_bytes(&[0; 18]),
            Err(TargetWireIdentityError::UnknownArchitecture(0))
        );
    }

    #[test]
    fn stack_commit_granule_and_call_entry_residue_cover_all_hosted_targets_and_reject_wasm() {
        for (target, expected_granule, expected_residue) in [
            (NativeTarget::linux_x64(), 4_096, 8),
            (NativeTarget::linux_arm64(), 4_096, 0),
            (NativeTarget::linux_riscv64(), 4_096, 0),
            (NativeTarget::macos_arm64(), 16_384, 0),
            (NativeTarget::macos_x64(), 4_096, 8),
            (NativeTarget::windows_x64(), 4_096, 8),
            (NativeTarget::windows_arm64(), 4_096, 0),
            (NativeTarget::uefi_x64(), 4_096, 8),
        ] {
            assert_eq!(
                target.stack_commit_granule_bytes(),
                Some(expected_granule),
                "{target:?}"
            );
            assert_eq!(
                target.call_entry_stack_residue_bytes(),
                Some(expected_residue),
                "{target:?}"
            );
        }
        assert_eq!(NativeTarget::hosted_targets().len(), 6);
        for target in NativeTarget::hosted_targets() {
            assert!(target.stack_commit_granule_bytes().is_some(), "{target:?}");
            assert!(
                target.call_entry_stack_residue_bytes().is_some(),
                "{target:?}"
            );
        }
        for rejected in [
            NativeTarget::wasm32_wasi(),
            NativeTarget::wasm32_freestanding(),
            NativeTarget::wasm32_wasi_p2(),
            NativeTarget::wasm64_wasi(),
            NativeTarget::wasm64_freestanding(),
            NativeTarget {
                architecture: Architecture::X86_64,
                object_format: ObjectFormat::WasmModule,
                pointer_size: 8,
                pointer_alignment: 8,
            },
            NativeTarget {
                architecture: Architecture::Aarch64,
                object_format: ObjectFormat::WasmComponent,
                pointer_size: 8,
                pointer_alignment: 8,
            },
            NativeTarget {
                architecture: Architecture::Wasm32,
                object_format: ObjectFormat::Elf,
                pointer_size: 4,
                pointer_alignment: 4,
            },
            NativeTarget {
                architecture: Architecture::Riscv64,
                object_format: ObjectFormat::MachO,
                pointer_size: 8,
                pointer_alignment: 8,
            },
        ] {
            assert_eq!(rejected.stack_commit_granule_bytes(), None, "{rejected:?}");
            assert_eq!(
                rejected.call_entry_stack_residue_bytes(),
                None,
                "{rejected:?}"
            );
        }
    }
}
