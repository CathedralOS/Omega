// We join each target's physical register model, instruction constraint catalog,
// conservative reservation profile, and ISA-owned selected constraint-key roster into
// a single validated allocator environment (`ValidatedTargetRegisterEnvironment`).
// `baseline_target_register_environment` builds and caches one instance per target
// process-wide — in a lock-free `OnceLock` table for the seven standard targets and a
// mutex-guarded fallback list for custom targets — behind an `Arc` so cloning handles
// across pipeline stages never copies the register model. Each environment seals its
// inputs into a `TargetRegisterEnvironmentIdentity` and lazily memoizes `TargetExitAbi`
// and `ValidatedPreservationStorageCatalog` on the same shared allocation.
//
// This crate supplies allocator, frame-planning, and immediate/displacement admission
// inputs without granting physical-home, machine-emission, or publication authority.
// Cross-architecture mismatches, inapplicable platform overlays (such as AArch64's x18
// reservation on Linux ELF), and targets without a selected-instruction ABI (Wasm,
// Alpha, Riscv64) fail closed here rather than reaching the allocator. Standalone
// validated physical register models for Alpha and Riscv64 are still exposed via the
// `alpha` and `riscv64` submodules.
//
// `catalog` owns the per-architecture dispatch to ISA crates for physical models,
// constraint catalogs, baseline reservation profiles, and selected constraint keys.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod riscv64;
pub use riscv64::{riscv64_register, validated_riscv64_physical_register_model};

mod alpha;
pub use alpha::{alpha_register, validated_alpha_physical_register_model};

mod catalog;
#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests;

pub use register_model::FrameAbiPreservationConvention;

use calling_conventions::MachineRegister;
use catalog::{
    conservative_baseline_reservation_profile, prepared_target_constraint_catalog,
    selected_constraint_keys, target_validated_physical_register_model,
};
use register_model::{
    PreparedRegisterConstraintCatalog, PreservationConvention, RegisterConstraintKey,
    RegisterInstructionConstraint, RegisterReservationProfile,
    RegisterReservationProfileValidationError, RegisterViewId,
    TargetRegisterEnvironmentConstraintKeys, TargetRegisterEnvironmentIdentity,
    ValidatedPhysicalRegisterModel, ValidatedPreservationStorageCatalog,
    ValidatedRegisterReservationProfile, target_register_environment_identity,
    validate_register_reservation_profile,
};
use selected_instructions::SelectedConstraintKeys;
use target::{Architecture, NativeTarget, ObjectFormat};
use target_aarch64::{
    AARCH64_PLATFORM_RESERVATION_OVERLAY, Aarch64RegisterConstraintCatalogValidationError,
    aarch64_fixed_register_view, aarch64_fixed_vector128_register_view,
    aarch64_reserves_platform_register,
};
use target_x86_64::{
    X86_64RegisterConstraintCatalogValidationError, x86_64_fixed_register_view,
    x86_64_preservation_convention_for_target,
};

fn standard_target_slot(target: NativeTarget) -> Option<usize> {
    if target == NativeTarget::linux_x64() {
        Some(0)
    } else if target == NativeTarget::macos_x64() {
        Some(1)
    } else if target == NativeTarget::windows_x64() {
        Some(2)
    } else if target == NativeTarget::uefi_x64() {
        Some(3)
    } else if target == NativeTarget::linux_arm64() {
        Some(4)
    } else if target == NativeTarget::macos_arm64() {
        Some(5)
    } else if target == NativeTarget::windows_arm64() {
        Some(6)
    } else {
        None
    }
}

pub fn baseline_target_register_environment(
    target: NativeTarget,
) -> Result<ValidatedTargetRegisterEnvironment, TargetRegisterEnvironmentValidationError> {
    if let Some(slot) = standard_target_slot(target) {
        static STANDARD: [std::sync::OnceLock<
            Result<ValidatedTargetRegisterEnvironment, TargetRegisterEnvironmentValidationError>,
        >; 7] = [const { std::sync::OnceLock::new() }; 7];
        return STANDARD[slot]
            .get_or_init(|| build_baseline_target_register_environment(target))
            .clone();
    }
    if matches!(
        target.architecture,
        Architecture::Wasm32 | Architecture::Wasm64 | Architecture::Alpha | Architecture::Riscv64
    ) {
        return Err(TargetRegisterEnvironmentValidationError::UnsupportedSelectedInstructionAbi);
    }
    static BUILT: std::sync::Mutex<
        Vec<(
            NativeTarget,
            Result<ValidatedTargetRegisterEnvironment, TargetRegisterEnvironmentValidationError>,
        )>,
    > = std::sync::Mutex::new(Vec::new());
    if let Ok(built) = BUILT.lock()
        && let Some((_, environment)) = built.iter().find(|(candidate, _)| *candidate == target)
    {
        return environment.clone();
    }
    let environment = build_baseline_target_register_environment(target);
    if let Ok(mut built) = BUILT.lock()
        && !built.iter().any(|(candidate, _)| *candidate == target)
    {
        built.push((target, environment.clone()));
    }
    environment
}

fn build_baseline_target_register_environment(
    target: NativeTarget,
) -> Result<ValidatedTargetRegisterEnvironment, TargetRegisterEnvironmentValidationError> {
    // The ISA crate validates its canonical model once per process; the
    // environment borrows that instance instead of copying and re-validating it.
    let validated = target_validated_physical_register_model(target)
        .ok_or(TargetRegisterEnvironmentValidationError::UnsupportedSelectedInstructionAbi)?;
    let constraints = prepared_target_constraint_catalog(target, validated)?;
    let reservations = conservative_baseline_reservation_profile(target, validated.model());
    assemble_target_register_environment(target, validated, constraints, reservations)
}

fn assemble_target_register_environment(
    target: NativeTarget,
    physical: &'static ValidatedPhysicalRegisterModel,
    constraints: PreparedRegisterConstraintCatalog,
    reservations: RegisterReservationProfile,
) -> Result<ValidatedTargetRegisterEnvironment, TargetRegisterEnvironmentValidationError> {
    if target.architecture != physical.model().architecture {
        return Err(
            TargetRegisterEnvironmentValidationError::TargetArchitectureMismatch {
                target: target.architecture,
                model: physical.model().architecture,
            },
        );
    }
    if constraints.architecture() != target.architecture {
        return Err(TargetRegisterEnvironmentValidationError::ConstraintArchitectureMismatch);
    }
    if constraints.physical_identity() != physical.identity() {
        return Err(TargetRegisterEnvironmentValidationError::ConstraintPhysicalModelMismatch);
    }
    let selected_keys = selected_constraint_keys(target)
        .ok_or(TargetRegisterEnvironmentValidationError::UnsupportedSelectedInstructionAbi)?;
    if reservations
        .active_overlays
        .iter()
        .any(|name| name.as_ref() == AARCH64_PLATFORM_RESERVATION_OVERLAY)
        && !aarch64_reserves_platform_register(target)
    {
        return Err(TargetRegisterEnvironmentValidationError::InapplicableReservationOverlay);
    }
    let reservations = validate_register_reservation_profile(reservations, target, physical)
        .map_err(TargetRegisterEnvironmentValidationError::Reservations)?;
    let identity = target_register_environment_identity(
        target,
        physical,
        &constraints,
        &reservations,
        &selected_keys.rows,
    );
    Ok(ValidatedTargetRegisterEnvironment::new(
        target,
        physical,
        constraints,
        reservations,
        selected_keys,
        identity,
    ))
}

/// Stage 05 asks for the environment once per body and later stages clone it
/// further, so the validated parts sit behind one `Arc` and a clone shares them
/// instead of copying the register model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedTargetRegisterEnvironment {
    parts: std::sync::Arc<TargetRegisterEnvironmentParts>,
}

#[derive(Debug)]
struct TargetRegisterEnvironmentParts {
    target: NativeTarget,
    // Every environment borrows the ISA crate's process-wide validated model.
    physical: &'static ValidatedPhysicalRegisterModel,
    constraints: PreparedRegisterConstraintCatalog,
    reservations: ValidatedRegisterReservationProfile,
    selected_keys: SelectedConstraintKeys,
    identity: TargetRegisterEnvironmentIdentity,
    // Lazily derived caches; excluded from `PartialEq` since they are determined by the fields above.
    exit_abi: std::sync::OnceLock<TargetExitAbi>,
    preservation_storage: std::sync::OnceLock<
        Result<ValidatedPreservationStorageCatalog, AbiPreservationSelectionError>,
    >,
}

impl PartialEq for TargetRegisterEnvironmentParts {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target
            && self.physical == other.physical
            && self.constraints == other.constraints
            && self.reservations == other.reservations
            && self.selected_keys == other.selected_keys
            && self.identity == other.identity
    }
}

impl Eq for TargetRegisterEnvironmentParts {}

/// Shared by scalar folding, graph admission and graph rewrites.
pub fn admits_scalar_unsigned_immediate(architecture: Architecture, immediate: u64) -> bool {
    match architecture {
        Architecture::X86_64 => immediate <= i32::MAX as u64,
        Architecture::Aarch64 => {
            target_aarch64::form_effects::add_sub_immediate_field(immediate).is_some()
        }
        Architecture::Riscv64 => immediate < 2048,
        Architecture::Wasm32 | Architecture::Wasm64 | Architecture::Alpha => false,
    }
}

pub fn admits_scalar_add_offset(architecture: Architecture, offset: i32) -> bool {
    match architecture {
        Architecture::X86_64 => true,
        Architecture::Riscv64 => (-2048..=2047).contains(&offset),
        Architecture::Aarch64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            admits_scalar_unsigned_immediate(architecture, u64::from(offset.unsigned_abs()))
        }
    }
}

impl ValidatedTargetRegisterEnvironment {
    fn new(
        target: NativeTarget,
        physical: &'static ValidatedPhysicalRegisterModel,
        constraints: PreparedRegisterConstraintCatalog,
        reservations: ValidatedRegisterReservationProfile,
        selected_keys: SelectedConstraintKeys,
        identity: TargetRegisterEnvironmentIdentity,
    ) -> Self {
        Self {
            parts: std::sync::Arc::new(TargetRegisterEnvironmentParts {
                target,
                physical,
                constraints,
                reservations,
                selected_keys,
                identity,
                exit_abi: std::sync::OnceLock::new(),
                preservation_storage: std::sync::OnceLock::new(),
            }),
        }
    }

    pub fn target(&self) -> NativeTarget {
        self.parts.target
    }

    pub fn admits_pointer_displacement(&self, byte_offset: u32, byte_size: u32) -> bool {
        if !matches!(byte_size, 1 | 2 | 4 | 8) {
            return false;
        }
        match self.parts.target.architecture {
            Architecture::X86_64 => byte_offset <= i32::MAX as u32,
            // AArch64 unsigned scaled-offset loads/stores carry a 12-bit imm12 scaled by access size.
            Architecture::Aarch64 => {
                byte_offset.is_multiple_of(byte_size) && byte_offset / byte_size <= 4095
            }
            // RV64 load/store immediates are 12-bit signed (-2048..=2047).
            Architecture::Riscv64 => byte_offset < 2048,
            Architecture::Wasm32 | Architecture::Wasm64 | Architecture::Alpha => false,
        }
    }

    pub fn admits_packed_vector_displacement(&self, byte_offset: u32, byte_size: u32) -> bool {
        match self.parts.target.architecture {
            Architecture::X86_64 => {
                matches!(byte_size, 4 | 8 | 16 | 32 | 64) && byte_offset <= i32::MAX as u32
            }
            // AArch64 accepts either 12-bit scaled offsets or 9-bit signed unscaled `ldur`/`stur` offsets (0..=255).
            Architecture::Aarch64 => {
                matches!(byte_size, 4 | 8 | 16)
                    && ((byte_offset.is_multiple_of(byte_size) && byte_offset / byte_size <= 4095)
                        || byte_offset <= 255)
            }
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => false,
        }
    }

    pub fn admits_scalar_unsigned_immediate(&self, immediate: u64) -> bool {
        admits_scalar_unsigned_immediate(self.parts.target.architecture, immediate)
    }

    pub fn physical(&self) -> &ValidatedPhysicalRegisterModel {
        self.parts.physical
    }

    pub fn constraints(&self) -> &PreparedRegisterConstraintCatalog {
        &self.parts.constraints
    }

    pub fn reservations(&self) -> &ValidatedRegisterReservationProfile {
        &self.parts.reservations
    }

    pub fn identity(&self) -> TargetRegisterEnvironmentIdentity {
        self.parts.identity
    }

    pub fn constraint(&self, key: RegisterConstraintKey) -> Option<&RegisterInstructionConstraint> {
        self.parts.constraints.constraint(key)
    }

    #[cfg(test)]
    pub(crate) fn scalar_call_constraint(&self) -> Option<&RegisterInstructionConstraint> {
        let key = self::catalog::scalar_call_constraint_key(self.parts.target)?;
        self.constraint(key)
    }

    /// Pick constraints by the callee's plan. Only statically bound machines
    /// can use the private bank on Windows.
    pub fn call_keys(
        &self,
        policy: calling_conventions::CallingPolicy,
        direct: bool,
    ) -> Option<&SelectedConstraintKeys> {
        use calling_conventions::CallingPolicy;
        use target_x86_64::{X86_64SelectedAbi, x86_64_call_bank};
        if self.target() == NativeTarget::windows_x64() {
            if policy == CallingPolicy::MicrosoftX64 {
                return Some(x86_64_call_bank(X86_64SelectedAbi::Microsoft));
            }
            return (direct && policy == CallingPolicy::SystemVAMD64)
                .then(|| x86_64_call_bank(X86_64SelectedAbi::SystemV));
        }
        (policy == CallingPolicy::native_for_target(self.target()))
            .then_some(&self.parts.selected_keys)
    }

    /// Borrow the validated constraint inventory for read-only instruction queries.
    pub fn selected_keys_ref(&self) -> &SelectedConstraintKeys {
        &self.parts.selected_keys
    }

    pub fn selected_keys(&self) -> SelectedConstraintKeys {
        self.selected_keys_ref().clone()
    }

    #[doc(hidden)]
    pub fn with_selected_keys_for_test(&self, selected_keys: SelectedConstraintKeys) -> Self {
        let identity = target_register_environment_identity(
            self.parts.target,
            self.parts.physical,
            &self.parts.constraints,
            &self.parts.reservations,
            &selected_keys.rows,
        );
        Self::new(
            self.parts.target,
            self.parts.physical,
            self.parts.constraints.clone(),
            self.parts.reservations.clone(),
            selected_keys,
            identity,
        )
    }

    pub fn allocation_constraint_keys(&self) -> TargetRegisterEnvironmentConstraintKeys {
        self.parts.selected_keys.rows.clone()
    }

    pub fn fixed_register_view(&self, register: MachineRegister) -> Option<RegisterViewId> {
        fixed_register_view(self.parts.physical, register)
    }

    pub fn fixed_vector128_register_view(
        &self,
        register: MachineRegister,
    ) -> Option<RegisterViewId> {
        fixed_vector128_register_view(self.parts.physical, register)
    }
}

pub fn fixed_register_view(
    physical: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    match physical.model().architecture {
        Architecture::X86_64 => x86_64_fixed_register_view(physical, register),
        Architecture::Aarch64 => aarch64_fixed_register_view(physical, register),
        Architecture::Riscv64 => {
            if let MachineRegister::RiscvX(index @ 0..=31) = register {
                Some(RegisterViewId(index.into()))
            } else if let MachineRegister::RiscvF(index @ 0..=31) = register {
                Some(RegisterViewId(32 + u16::from(index)))
            } else {
                None
            }
        }
        Architecture::Alpha => {
            if let MachineRegister::Alpha(index) = register {
                Some(RegisterViewId(index.into()))
            } else {
                None
            }
        }
        Architecture::Wasm32 | Architecture::Wasm64 => None,
    }
}

pub fn fixed_vector128_register_view(
    physical: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    match physical.model().architecture {
        Architecture::X86_64 => matches!(register, MachineRegister::X86Xmm(_))
            .then(|| x86_64_fixed_register_view(physical, register))
            .flatten(),
        Architecture::Aarch64 => aarch64_fixed_vector128_register_view(physical, register),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => None,
    }
}

#[derive(Debug, Clone, Copy)]
pub struct SelectedAbiPreservation<'model> {
    pub kind: FrameAbiPreservationConvention,
    pub convention: &'model PreservationConvention,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbiPreservationSelectionError {
    UnsupportedTargetConvention,
}

/// Canonical frame ABI preservation convention for a native target, or `None`
/// for non-native (Wasm) or mismatched `(Architecture, ObjectFormat)` pairs.
pub const fn frame_abi_preservation_convention(
    target: NativeTarget,
) -> Option<FrameAbiPreservationConvention> {
    match (target.architecture, target.object_format) {
        (Architecture::X86_64, ObjectFormat::Elf | ObjectFormat::MachO) => {
            Some(FrameAbiPreservationConvention::SystemVAMD64)
        }
        (Architecture::X86_64, ObjectFormat::Coff) => {
            Some(FrameAbiPreservationConvention::MicrosoftX64)
        }
        (Architecture::Aarch64, ObjectFormat::Elf) => Some(FrameAbiPreservationConvention::Aapcs64),
        // Windows ARM64 reserves x18 for the TEB, matching Darwin AAPCS64 preservation.
        (Architecture::Aarch64, ObjectFormat::MachO | ObjectFormat::Coff) => {
            Some(FrameAbiPreservationConvention::DarwinAapcs64)
        }
        (
            Architecture::X86_64 | Architecture::Aarch64,
            ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape,
        )
        | (
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64,
            ObjectFormat::Elf
            | ObjectFormat::MachO
            | ObjectFormat::Coff
            | ObjectFormat::WasmModule
            | ObjectFormat::WasmComponent
            | ObjectFormat::AlphaTape,
        ) => None,
    }
}

/// Only register preservation comes from System V. In particular its red
/// zone and stack commitment policy are never used for a Windows frame.
pub fn private_x64_saved_units(
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<&[register_model::RegisterUnitId]> {
    physical
        .model()
        .convention_named("system-v-amd64")
        .map(|convention| convention.callee_saved.as_slice())
}

pub fn selected_abi_preservation(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<SelectedAbiPreservation<'_>, AbiPreservationSelectionError> {
    let target = environment.target();
    let kind = frame_abi_preservation_convention(target)
        .ok_or(AbiPreservationSelectionError::UnsupportedTargetConvention)?;
    let convention = match kind {
        FrameAbiPreservationConvention::SystemVAMD64
        | FrameAbiPreservationConvention::MicrosoftX64 => {
            x86_64_preservation_convention_for_target(environment.physical(), target)
        }
        FrameAbiPreservationConvention::Aapcs64 | FrameAbiPreservationConvention::DarwinAapcs64 => {
            target_aarch64::aarch64_preservation_convention_for_target(
                environment.physical(),
                target,
            )
        }
    };
    convention
        .map(|convention| SelectedAbiPreservation { kind, convention })
        .ok_or(AbiPreservationSelectionError::UnsupportedTargetConvention)
}

/// Encoding carries the selected preservation convention and allowed supervisor
/// calls to the exit checker. The slot belongs to this exact physical register model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetExitAbi {
    target: NativeTarget,
    model: register_model::PhysicalRegisterModelIdentity, // Checked in `preservation()` before indexing `conventions`.
    preservation: Option<(FrameAbiPreservationConvention, usize)>, // Index into `physical.model().conventions`.
    system_calls: std::sync::Arc<[register_model::RegisterConstraintKey]>,
}

impl TargetExitAbi {
    pub fn from_environment(environment: &ValidatedTargetRegisterEnvironment) -> Self {
        environment
            .parts
            .exit_abi
            .get_or_init(|| {
                let physical = environment.physical();
                let target = environment.target();
                let preservation =
                    selected_abi_preservation(environment)
                        .ok()
                        .and_then(|selected| {
                            physical
                                .model()
                                .conventions
                                .iter()
                                .position(|convention| {
                                    std::ptr::eq(convention, selected.convention)
                                })
                                .map(|slot| (selected.kind, slot))
                        });
                let system_calls: std::sync::Arc<[register_model::RegisterConstraintKey]> =
                    if target == NativeTarget::linux_x64() {
                        target_x86_64::x86_64_linux_system_call_keys().into()
                    } else if target == NativeTarget::linux_arm64() {
                        target_aarch64::aarch64_linux_system_call_keys().into()
                    } else {
                        std::sync::Arc::from([])
                    };
                Self {
                    target,
                    model: physical.identity(),
                    preservation,
                    system_calls,
                }
            })
            .clone()
    }

    pub fn target(&self) -> NativeTarget {
        self.target
    }

    pub fn model(&self) -> register_model::PhysicalRegisterModelIdentity {
        self.model
    }

    pub fn preservation<'a>(
        &self,
        physical: &'a ValidatedPhysicalRegisterModel,
    ) -> Option<SelectedAbiPreservation<'a>> {
        if physical.identity() != self.model {
            return None;
        }
        let (kind, slot) = self.preservation?;
        Some(SelectedAbiPreservation {
            kind,
            convention: physical.model().conventions.get(slot)?,
        })
    }

    pub fn allows_system_call(&self, constraint: register_model::RegisterConstraintKey) -> bool {
        self.system_calls.contains(&constraint)
    }
}

pub fn selected_preservation_storage_catalog(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<ValidatedPreservationStorageCatalog, AbiPreservationSelectionError> {
    environment
        .parts
        .preservation_storage
        .get_or_init(|| match environment.target().architecture {
            Architecture::X86_64 => target_x86_64::x86_64_preservation_storage_catalog(
                environment.physical(),
                environment.target(),
            )
            .map_err(|_| AbiPreservationSelectionError::UnsupportedTargetConvention),
            Architecture::Aarch64 => target_aarch64::aarch64_preservation_storage_catalog(
                environment.physical(),
                environment.target(),
            )
            .map_err(|_| AbiPreservationSelectionError::UnsupportedTargetConvention),
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => {
                Err(AbiPreservationSelectionError::UnsupportedTargetConvention)
            }
        })
        .clone()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetRegisterEnvironmentValidationError {
    TargetArchitectureMismatch {
        target: Architecture,
        model: Architecture,
    },
    ConstraintArchitectureMismatch,
    ConstraintPhysicalModelMismatch,
    X86_64(X86_64RegisterConstraintCatalogValidationError),
    Aarch64(Aarch64RegisterConstraintCatalogValidationError),
    Reservations(RegisterReservationProfileValidationError),
    InapplicableReservationOverlay,
    UnsupportedSelectedInstructionAbi,
}

impl std::fmt::Display for TargetRegisterEnvironmentValidationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "invalid target register environment: {self:?}")
    }
}

impl std::error::Error for TargetRegisterEnvironmentValidationError {}

#[cfg(test)]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
