// Register reservation overlays, active reservation profiles, and validation binding
// a profile's active overlays to a validated physical register model and target.

use crate::identities;
use crate::identities::{PhysicalRegisterModelIdentity, RegisterReservationProfileIdentity};
use crate::{RegisterUnitId, ValidatedPhysicalRegisterModel};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReservationReason {
    Architectural,
    StackPointer,
    FramePointer,
    Platform,
    Dispatch,
    Metering,
    Syscall,
    InlineAssembly,
    Backend,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterReservationOverlay {
    pub name: Arc<str>,
    pub reason: ReservationReason,
    pub units: Vec<RegisterUnitId>, // Non-empty, strictly sorted physical unit IDs.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterReservationProfile {
    pub name: Arc<str>,                 // Non-empty profile identifier.
    pub active_overlays: Vec<Arc<str>>, // Strictly sorted unique overlay names declared in the model.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedRegisterReservationProfile {
    profile: RegisterReservationProfile,
    target: target::NativeTarget,
    physical: PhysicalRegisterModelIdentity,
    reserved_units: Vec<RegisterUnitId>, // Sorted, deduplicated union of active overlays' units.
    identity: RegisterReservationProfileIdentity,
}

impl ValidatedRegisterReservationProfile {
    pub const fn profile(&self) -> &RegisterReservationProfile {
        &self.profile
    }

    pub const fn target(&self) -> target::NativeTarget {
        self.target
    }

    pub const fn physical_identity(&self) -> PhysicalRegisterModelIdentity {
        self.physical
    }

    pub fn reserved_units(&self) -> &[RegisterUnitId] {
        &self.reserved_units
    }

    pub const fn identity(&self) -> RegisterReservationProfileIdentity {
        self.identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterReservationProfileValidationError {
    EmptyName,
    TargetArchitectureMismatch,
    NonCanonicalOverlayNames,
    UnknownOverlay(Arc<str>),
}

invalid_display!(
    RegisterReservationProfileValidationError,
    "invalid register reservation profile"
);

impl std::error::Error for RegisterReservationProfileValidationError {}

pub fn validate_register_reservation_profile(
    profile: RegisterReservationProfile,
    target: target::NativeTarget,
    model: &ValidatedPhysicalRegisterModel,
) -> Result<ValidatedRegisterReservationProfile, RegisterReservationProfileValidationError> {
    if profile.name.is_empty() {
        return Err(RegisterReservationProfileValidationError::EmptyName);
    }
    if target.architecture != model.model().architecture {
        return Err(RegisterReservationProfileValidationError::TargetArchitectureMismatch);
    }
    if profile
        .active_overlays
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
    {
        return Err(RegisterReservationProfileValidationError::NonCanonicalOverlayNames);
    }
    let reserved_units = if profile.active_overlays.is_empty() {
        Vec::new()
    } else {
        let reservations = &model.model().reservations;
        let mut reserved_units = Vec::new();
        for name in &profile.active_overlays {
            let Some(overlay) = reservations.iter().find(|overlay| overlay.name == *name) else {
                return Err(RegisterReservationProfileValidationError::UnknownOverlay(
                    name.clone(),
                ));
            };
            reserved_units.extend_from_slice(&overlay.units);
        }
        if reserved_units.windows(2).any(|pair| pair[0] >= pair[1]) {
            reserved_units.sort_unstable();
            reserved_units.dedup();
        }
        reserved_units
    };
    let identity = identities::register_reservation_profile_identity(
        target,
        model.identity(),
        &profile,
        &reserved_units,
    );
    Ok(ValidatedRegisterReservationProfile {
        profile,
        target,
        physical: model.identity(),
        reserved_units,
        identity,
    })
}

pub fn sorted_units(units: impl IntoIterator<Item = RegisterUnitId>) -> Vec<RegisterUnitId> {
    let mut units = units.into_iter().collect::<Vec<_>>();
    if units.windows(2).any(|pair| pair[0] >= pair[1]) {
        units.sort_unstable();
        units.dedup();
    }
    units
}

pub fn reservation_overlay(
    name: &str,
    reason: ReservationReason,
    units: Vec<RegisterUnitId>,
) -> RegisterReservationOverlay {
    RegisterReservationOverlay {
        name: name.into(),
        reason,
        units: sorted_units(units),
    }
}
