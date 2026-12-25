// Per-target dispatch to ISA crates for validated physical register models, constraint
// catalogs, conservative baseline reservation profiles, and selected constraint-key rosters.

#[cfg(test)]
use register_model::RegisterConstraintKey;
use register_model::{
    PhysicalRegisterModel, PreparedRegisterConstraintCatalog, RegisterReservationProfile,
    ValidatedPhysicalRegisterModel,
};
use selected_instructions::SelectedConstraintKeys;
use target::{Architecture, NativeTarget};
#[cfg(test)]
use target_aarch64::{AARCH64_AAPCS64_CALL, AARCH64_DARWIN_CALL};
use target_aarch64::{
    AARCH64_PLATFORM_RESERVATION_OVERLAY, aarch64_reserves_platform_register,
    prepare_aarch64_register_constraint_catalog, validated_aarch64_physical_register_model,
};
#[cfg(test)]
use target_x86_64::{X86_64_MICROSOFT_CALL, X86_64_SYSTEM_V_CALL};
use target_x86_64::{
    prepare_x86_64_register_constraint_catalog, validated_x86_64_physical_register_model,
};

pub(super) fn target_validated_physical_register_model(
    target: NativeTarget,
) -> Option<&'static ValidatedPhysicalRegisterModel> {
    match target.architecture {
        Architecture::X86_64 => Some(validated_x86_64_physical_register_model()),
        Architecture::Aarch64 => Some(validated_aarch64_physical_register_model()),
        Architecture::Alpha => Some(super::validated_alpha_physical_register_model()),
        Architecture::Riscv64 => Some(super::validated_riscv64_physical_register_model()),
        Architecture::Wasm32 | Architecture::Wasm64 => None,
    }
}

pub(super) fn prepared_target_constraint_catalog(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<PreparedRegisterConstraintCatalog, super::TargetRegisterEnvironmentValidationError> {
    match target.architecture {
        Architecture::X86_64 => prepare_x86_64_register_constraint_catalog(physical)
            .map_err(super::TargetRegisterEnvironmentValidationError::X86_64),
        Architecture::Aarch64 => prepare_aarch64_register_constraint_catalog(physical)
            .map_err(super::TargetRegisterEnvironmentValidationError::Aarch64),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => {
            Err(super::TargetRegisterEnvironmentValidationError::UnsupportedSelectedInstructionAbi)
        }
    }
}

pub(super) fn conservative_baseline_reservation_profile(
    target: NativeTarget,
    physical: &PhysicalRegisterModel,
) -> RegisterReservationProfile {
    // The x18 platform overlay applies to Windows ARM64 (TEB pointer) as well
    // as Apple targets; the ISA crate owns which targets reserve it.
    // On x86-64, fixed-frame rsp-relative unwinding (.eh_frame / .xdata) does
    // not maintain a dedicated frame pointer in rbp, and baseline codegen does
    // not dedicate r14 (dispatch) or r15 (metering). Leaving those three
    // callee-saved GPRs allocatable expands x86-64 from 12 to 15 GPRs (and
    // from 3 to 6 callee-saved GPRs).
    // On AArch64, fixed-frame sp-relative unwinding (.eh_frame / .xdata) does
    // not maintain a dedicated frame pointer in x29, and baseline codegen does
    // not dedicate x27 (dispatch) or x28 (metering). Leaving those three
    // callee-saved GPRs allocatable expands AArch64 from 8 to 11 callee-saved
    // GPRs (`x19..=x29`, matching the preservation catalog and post-allocation
    // reload mask).
    let mut active_overlays = Vec::with_capacity(physical.reservations.len());
    for overlay in &physical.reservations {
        let active = match target.architecture {
            Architecture::Aarch64 => {
                !matches!(
                    overlay.reason,
                    register_model::ReservationReason::FramePointer
                        | register_model::ReservationReason::Dispatch
                        | register_model::ReservationReason::Metering
                ) && (overlay.name.as_ref() != AARCH64_PLATFORM_RESERVATION_OVERLAY
                    || aarch64_reserves_platform_register(target))
            }
            Architecture::X86_64 => !matches!(
                overlay.reason,
                register_model::ReservationReason::FramePointer
                    | register_model::ReservationReason::Dispatch
                    | register_model::ReservationReason::Metering
            ),
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => true,
        };
        if active {
            active_overlays.push(overlay.name.clone());
        }
    }
    if active_overlays.len() > 1 && !active_overlays.is_sorted() {
        active_overlays.sort_unstable();
    }
    RegisterReservationProfile {
        name: "omega.conservative-baseline-v1".into(),
        active_overlays,
    }
}

pub(super) fn selected_constraint_keys(target: NativeTarget) -> Option<SelectedConstraintKeys> {
    match target.architecture {
        Architecture::X86_64 => target_x86_64::x86_64_selected_constraint_keys(target),
        Architecture::Aarch64 => target_aarch64::aarch64_selected_constraint_keys(target),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => None,
    }
}

#[test]
fn float_result_policy_keys_are_declared_for_every_hosted_target() {
    for target in NativeTarget::hosted_targets() {
        let (trapping, saturating) = match target.architecture {
            Architecture::Aarch64 => (
                target_aarch64::AARCH64_FLOAT_RESULT_TRAPPING,
                target_aarch64::AARCH64_FLOAT_RESULT_SATURATING,
            ),
            Architecture::X86_64 => (
                target_x86_64::X86_64_FLOAT_RESULT_TRAPPING,
                target_x86_64::X86_64_FLOAT_RESULT_SATURATING,
            ),
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        };
        let keys = selected_constraint_keys(target).unwrap();
        assert_eq!(keys.float_result_trapping, Some(trapping));
        assert_eq!(keys.float_result_saturating, Some(saturating));
    }
}

#[cfg(test)]
pub(super) const fn scalar_call_constraint_key(
    target: NativeTarget,
) -> Option<RegisterConstraintKey> {
    match super::frame_abi_preservation_convention(target) {
        Some(super::FrameAbiPreservationConvention::SystemVAMD64) => Some(X86_64_SYSTEM_V_CALL),
        Some(super::FrameAbiPreservationConvention::MicrosoftX64) => Some(X86_64_MICROSOFT_CALL),
        Some(super::FrameAbiPreservationConvention::Aapcs64) => Some(AARCH64_AAPCS64_CALL),
        Some(super::FrameAbiPreservationConvention::DarwinAapcs64) => Some(AARCH64_DARWIN_CALL),
        None => None,
    }
}
