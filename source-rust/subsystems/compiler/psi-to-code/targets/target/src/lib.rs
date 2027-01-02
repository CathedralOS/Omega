// We define the target-description vocabulary for native compilation:
// deployment profiles (`target_profile`), symbolic target-observation promises
// (`target_semantics`), canonical float realization tables (`float_realization`),
// per-target CPU/SIMD feature policies and requirements (`cpu_feature_policies`,
// `simd_features`, `x86_features`, `aarch64_features`), ELF interpreter plans
// (`elf_loader`), normalized foreign and component import locators
// (`foreign_locator`, `component_locator`), executable image requests
// (`image_request`), entry-package source commitments (`entry_contract`),
// Linux filesystem syscall tables (`linux_filesystem`), operand machine models
// (`machine_model`), explicit target-set normalization (`explicit_target_set`),
// and authored application metadata (`HostedApplicationIntent`,
// `NativeApplicationMetadata`, `ApplicationIdentifier`).
//
// Start at `target_profile.rs` for the canonical `TargetProfile` catalog,
// `NativeTarget` triples, and program-entry slot declarations. Import
// identities across `image/foreign_locator.rs` and `image/component_locator.rs` seal their
// coordinates with domain-separated BLAKE3 digests.

// We intentionally keep target descriptions separate from byte emission, source
// evaluation, and host probing so every downstream stage consumes one closed
// catalog of target identities and physical boundary requirements without
// inferring policy from the build host or re-parsing raw locator strings.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub(crate) use ::wire::codec_bytes;
pub(crate) use ::wire::digest_encoder;

mod data_oblivious;
mod explicit_target_set;
mod features;
mod image;
mod machine_model;
mod microarch;
mod target_profile;
mod target_semantics;
mod timing_state;

pub use data_oblivious::{
    DataObliviousTimingModel, SecretTimingViolationKind, supports_secret_data,
};
pub use image::entry_contract;
pub use timing_state::{
    SaveCarrier, TimingFeatureEvidence, TimingIntervalEntry, TimingSaveId, TimingStateError,
    TimingStateEvent, TimingStateTracker,
};

pub use features::aarch64_features::{
    Aarch64FeatureRequirement, aarch64_linux_probe, aarch64_macos_probe, aarch64_windows_probe,
};
pub use features::cpu_feature_policies::target_cpu_feature_policies;
pub use features::float_realization::{
    CANONICAL_FLOAT_OPERATIONS, CanonicalFloatRealization, CheckedFloatMachine,
    FloatControlObligation, FloatIsaAdmission, NumericOperationSupport,
    canonical_float_operation_name,
};
pub use features::simd_features::{
    TargetBaselineFeatures, check_packed_primitive_for_aarch64, check_packed_primitive_for_x86,
    target_profile_baseline_features,
};
pub use features::x86_features::{
    AdmittedX86ScalarFmaProvider, X86_SCALAR_FMA_REQUIRED_FEATURES, X86DeploymentFeatures,
    X86FeatureRequirement, X86ScalarFmaDifferentialReceipt, X86ScalarFmaSlot,
};
pub use image::component_locator::{
    ImportLocatorIdentityDigest, NormalizedComponentLocator, NormalizedImportLocator,
    NormalizedImportLocatorRef, component_export_slot,
};
pub use image::elf_loader::{
    ELF_INTERPRETER_TARGET_PROFILES, NormalizedElfInterpreterPlan,
    declared_elf_interpreter_default, normalize_elf_interpreter_plan,
};
pub use image::foreign_locator::{
    ForeignLocatorCandidate, ForeignLocatorIdentityDigest, ForeignLocatorValidationError,
    NormalizedForeignLocator, evaluated_syscall_identity_digest, normalize_foreign_locator,
};
pub use image::image_request::{
    ExecutableImageEmissionRequest, ForeignSharedLibraryDataRelocation,
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, ImageApplicationMetadataError, WasmProviderExport,
    native_provider_export_symbol, wasm_provider_export_name,
};
pub use image::linux_filesystem::LinuxFilesystemOperation;
pub use language_core::cpu_features::{
    Aarch64FeatureSet, Aarch64TargetFeature, CpuFeature, CpuFeaturePolicy, CpuFeatureSet,
    SimdTargetFeatureRequirement, TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature,
    packed_primitive_features,
};

pub use explicit_target_set::ExplicitTargetSet;
pub use machine_model::MachineModel;
pub use microarch::MicroarchProfile;
pub use target_profile::{
    Architecture, CASE_TAG_BYTE_ALIGNMENT, CASE_TAG_BYTE_SIZE, HostedIntrinsicBundle,
    IOS_LOADER_STACK_LIMIT_BYTES, LOADER_STACK_HEADROOM_BYTES, MachoPlatform, NativeTarget,
    ObjectFormat, ProgramEntryArgument, ProgramEntryCallingConvention,
    ProgramEntryPhysicalContractPackage, ProgramEntrySchema, ProgramEntrySlotDeclaration,
    ProgramEntrySlots, ProgramStorageEntryRootRole, TargetPlatformFamily, TargetProfile,
    TargetWireIdentityError, WASM_SHADOW_STACK_RESERVE_BYTES, WINDOWS_LOADER_STACK_RESERVE_BYTES,
};
pub use target_semantics::{
    SymbolicTargetObservationApplication, TargetEntryStackGuarantee, TargetSemantics, UefiX86_64,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostedApplicationIntent {
    Console,
    Gui,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NativeApplicationMetadata {
    pub name: Option<String>, // Validated authored application name; absent for other project roles.
    pub intent: Option<HostedApplicationIntent>, // Console vs. GUI intent; `None` for freestanding/UEFI images.
    pub identifier: Option<ApplicationIdentifier>, // Identity bound into signing and application-package publication.
    pub subsystem: u16, // PE/COFF subsystem code (e.g. 3 = console, 10 = EFI application).
    pub elf_interpreter: Option<crate::NormalizedElfInterpreterPlan>, // Effective ELF loader of the realized target, or `None` for targets without `PT_INTERP`.
    pub foreign_shared_library: Option<ForeignSharedLibraryRequest>, // Target-scoped foreign shared-library export plan for `BuildProduct::SharedLibrary`.
    pub wasm_provider_exports: Vec<WasmProviderExport>, // Checked `Build::export_provider` entries resolved for WebAssembly emission.
}

impl TargetProfile {
    /// Image contract for a standalone Psi input with no source Build settings.
    pub fn standalone_application_metadata(self) -> NativeApplicationMetadata {
        let (intent, subsystem) = match self {
            Self::UefiX64 => (None, 10), // IMAGE_SUBSYSTEM_EFI_APPLICATION
            Self::LinuxArm64
            | Self::LinuxX64
            | Self::MacosArm64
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
            | Self::LinuxRiscv64 => (Some(HostedApplicationIntent::Console), 3),
        };
        NativeApplicationMetadata {
            intent,
            subsystem,
            elf_interpreter: declared_elf_interpreter_default(self),
            ..Default::default()
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ApplicationIdentifier(String);

impl ApplicationIdentifier {
    pub fn new(bytes: &[u8]) -> Result<Self, &'static str> {
        if bytes.is_empty() {
            return Err("identifier is empty");
        }
        if !bytes.is_ascii() {
            return Err("identifier is not ASCII");
        }
        if bytes.iter().any(|byte| {
            !matches!(
                byte,
                b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'.' | b'-'
            )
        }) {
            return Err("identifier contains a byte outside `A-Z a-z 0-9 . -`");
        }
        if bytes
            .split(|byte| *byte == b'.')
            .any(|segment| segment.is_empty())
        {
            return Err("identifier has an empty `.`-separated segment");
        }
        Ok(Self(
            String::from_utf8(bytes.to_vec()).expect("ASCII identifier bytes are UTF-8"),
        ))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}
