// BA1-04 owned runtime provider admission, sealing, and custody policy checks.
//
// Matches `wiki/spec/build/component_publication.md#owned-runtime-providers`
// and `#returned-values-and-custody` alongside canonical `fixed_image.omg`
// (`source/subsystems/compiler/psi/semantics/execution/fixed-image/fixed_image.omg`).
//
// Note on two Pure-Omega interpreter mirror divergences intentionally avoided here:
// 1. `PROVIDER_OP_VIEW_BACKING` (6) allows detached/permanent backing even when
//    `installed_era_pin == 0` (matching `wiki/spec/` and `fixed_image.omg`).
// 2. `PROVIDER_OP_CUSTODY_TRANSFER` (7) rejects active borrow/extracted-callable
//    loans with `PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN` before checking
//    established custody and receiver receipt (matching `fixed_image.omg`).

use access_admission::WriteXorExecuteMode;

use crate::executable_installation::wx_mode_from_policy_tag;

pub const SEALED_INTRINSIC_OWNED_PROVIDER_TAG: u8 = 15;

pub const WX_HARDWARE_ENFORCED: u8 = 0;
pub const WX_CONVENTION_ONLY: u8 = 1;
pub const WX_UNSUPPORTED: u8 = 2;

pub const PLACEMENT_DECODED_ADMITTED: u8 = 0;
pub const PLACEMENT_MATERIALIZED_RW_NO_EXEC: u8 = 1;
pub const PLACEMENT_FROZEN_RO_NO_EXEC: u8 = 2;
pub const PLACEMENT_VALIDATED_FINAL_BYTES: u8 = 3;
pub const PLACEMENT_INSTALLED_RX: u8 = 4;
pub const PLACEMENT_RETIRED_RW: u8 = 5;
pub const PLACEMENT_QUARANTINED: u8 = 6;

pub const PROVIDER_LOAD_OK: u8 = 0;
pub const PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT: u8 = 1;
pub const PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH: u8 = 2;
pub const PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH: u8 = 3;
pub const PROVIDER_LOAD_ERR_TARGET_MISMATCH: u8 = 4;
pub const PROVIDER_LOAD_ERR_PLACEMENT_INCOMPLETE: u8 = 5;
pub const PROVIDER_LOAD_ERR_WX_UNSUPPORTED: u8 = 6;
pub const PROVIDER_LOAD_ERR_MISSING_ERA_PIN: u8 = 7;
pub const PROVIDER_LOAD_ERR_EXCLUSION_DROPPED: u8 = 8;
pub const PROVIDER_LOAD_ERR_RESOURCE_PROVISION_EXCEEDED: u8 = 9;
pub const PROVIDER_LOAD_ERR_NATIVE_PLACEMENT_UNAUTHORIZED: u8 = 10;
pub const PROVIDER_LOAD_ERR_REQUIREMENT_NOT_MATERIALIZABLE: u8 = 11;
pub const PROVIDER_LOAD_ERR_FORGED_CONSTRUCTION_ORIGIN: u8 = 12;
pub const PROVIDER_LOAD_ERR_UNACCOUNTED_STAGED_RESOURCES: u8 = 13;

pub const PROVIDER_ORIGIN_LOAD_PROVIDER: u8 = 0;
pub const PROVIDER_ORIGIN_STRUCT_LITERAL: u8 = 1;
pub const PROVIDER_ORIGIN_ZERO_PROVISIONED: u8 = 2;
pub const PROVIDER_ORIGIN_RAW_CODE_ADDRESS: u8 = 3;
pub const PROVIDER_ORIGIN_COPIED_QUALIFICATION: u8 = 4;
pub const PROVIDER_ORIGIN_DISPLAY_NAME_MATCH: u8 = 5;

pub const PROVIDER_CARRIER_OK: u8 = 0;
pub const PROVIDER_CARRIER_ERR_NOT_OWNED_PROVIDER_INTRINSIC: u8 = 1;
pub const PROVIDER_CARRIER_ERR_COPY_FORBIDDEN: u8 = 2;
pub const PROVIDER_CARRIER_ERR_ZERO_INIT_FORBIDDEN: u8 = 3;
pub const PROVIDER_CARRIER_ERR_DIRECT_CONSTRUCTION_FORBIDDEN: u8 = 4;
pub const PROVIDER_CARRIER_ERR_DIRECT_FIELD_ACCESS_FORBIDDEN: u8 = 5;
pub const PROVIDER_CARRIER_ERR_MISSING_ERA_PIN: u8 = 6;

pub const PROVIDER_CUSTODY_OK: u8 = 0;
pub const PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN: u8 = 1;
pub const PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN: u8 = 2;
pub const PROVIDER_CUSTODY_ERR_COPY_CANNOT_MINT_PIN: u8 = 3;
pub const PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED: u8 = 4;
pub const PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT: u8 = 5;
pub const PROVIDER_CUSTODY_ERR_VIEW_UNRETAINED_BACKING: u8 = 6;
pub const PROVIDER_CUSTODY_ERR_UNESTABLISHED_TRANSFER: u8 = 7;
pub const PROVIDER_CUSTODY_ERR_UNKNOWN_OPERATION: u8 = 8;

pub const PROVIDER_OP_GET_BORROW: u8 = 0;
pub const PROVIDER_OP_MOVE_TRANSFER: u8 = 1;
pub const PROVIDER_OP_REPLACE_OVERWRITE: u8 = 2;
pub const PROVIDER_OP_COPY_DUPLICATE: u8 = 3;
pub const PROVIDER_OP_CHECKED_DUPLICATE: u8 = 4;
pub const PROVIDER_OP_RETIRE_ERA: u8 = 5;
pub const PROVIDER_OP_VIEW_BACKING: u8 = 6;
pub const PROVIDER_OP_CUSTODY_TRANSFER: u8 = 7;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderLoadRequest {
    pub verified_component_admitted: bool,
    pub description_image_digest: u64,
    pub actual_image_digest: u64,
    pub exported_requirement_id: u64,
    pub target_profile: u8,
    pub placement_phase: u8,
    pub wx_mode: u8,
    pub installed_era_pin: u64,
    pub policy_admits_imports: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderLoadPolicyInput {
    pub request: ProviderLoadRequest,
    pub construction_origin: u8,
    pub requirement_closed_materializable: bool,
    pub exclusions_preserved: bool,
    pub reuses_weaker_policy_receipt: bool,
    pub stack_demand_bytes: u64,
    pub stack_provision_bytes: u64,
    pub work_demand_units: u64,
    pub work_provision_units: u64,
    pub uses_native_placement: bool,
    pub native_placement_authorized: bool,
    pub staged_resources_accounted: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnedProviderCarrierCheck {
    pub sealed_intrinsic_tag: u8,
    pub is_copyable: bool,
    pub is_zero_provisioned: bool,
    pub constructed_by_load_provider: bool,
    pub attempts_direct_field_access: bool,
    pub installed_era_pin: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnedProviderCustodyState {
    pub installed_era_pin: u64,
    pub active_borrow_loans: u64,
    pub active_extracted_callable_loans: u64,
    pub active_era_pins: u64,
    pub foreign_or_leaked_retention: bool,
    pub replacement_admission_status: u8,
    pub checked_duplication_is_non_copy: bool,
    pub view_backing_detached_or_permanent: bool,
    pub view_linked_to_era_pin_input: bool,
    pub custody_established_not_postcondition_only: bool,
    pub receiver_acknowledgement_or_receipt: bool,
}

/// Computes the canonical unprefixed BLAKE3 digest matching Pure-Omega's `compute_bytes_digest`.
#[inline]
pub fn compute_provider_bytes_digest(bytes: &[u8]) -> [u8; 32] {
    let mut encoder = wire::digest_encoder::DomainDigestEncoder::new(b"");
    encoder.raw(bytes);
    encoder.finish()
}

pub fn validate_load_provider_admission(
    request: ProviderLoadRequest,
    expected_requirement_id: u64,
    expected_target_profile: u8,
) -> u8 {
    if !request.verified_component_admitted || !request.policy_admits_imports {
        PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT
    } else if request.description_image_digest == 0
        || request.description_image_digest != request.actual_image_digest
    {
        PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH
    } else if expected_requirement_id == 0
        || request.exported_requirement_id != expected_requirement_id
    {
        PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH
    } else if request.target_profile != expected_target_profile {
        PROVIDER_LOAD_ERR_TARGET_MISMATCH
    } else if request.placement_phase != PLACEMENT_INSTALLED_RX {
        PROVIDER_LOAD_ERR_PLACEMENT_INCOMPLETE
    } else if matches!(
        wx_mode_from_policy_tag(request.wx_mode),
        WriteXorExecuteMode::Unsupported
    ) {
        PROVIDER_LOAD_ERR_WX_UNSUPPORTED
    } else if request.installed_era_pin == 0 {
        PROVIDER_LOAD_ERR_MISSING_ERA_PIN
    } else {
        PROVIDER_LOAD_OK
    }
}

pub fn validate_load_provider_policy(
    policy_input: ProviderLoadPolicyInput,
    expected_requirement_id: u64,
    expected_target_profile: u8,
) -> u8 {
    if policy_input.construction_origin != PROVIDER_ORIGIN_LOAD_PROVIDER {
        PROVIDER_LOAD_ERR_FORGED_CONSTRUCTION_ORIGIN
    } else if !policy_input.requirement_closed_materializable {
        PROVIDER_LOAD_ERR_REQUIREMENT_NOT_MATERIALIZABLE
    } else if !policy_input.staged_resources_accounted {
        PROVIDER_LOAD_ERR_UNACCOUNTED_STAGED_RESOURCES
    } else if policy_input.uses_native_placement && !policy_input.native_placement_authorized {
        PROVIDER_LOAD_ERR_NATIVE_PLACEMENT_UNAUTHORIZED
    } else if !policy_input.exclusions_preserved || policy_input.reuses_weaker_policy_receipt {
        PROVIDER_LOAD_ERR_EXCLUSION_DROPPED
    } else if policy_input.stack_demand_bytes > policy_input.stack_provision_bytes
        || policy_input.work_demand_units > policy_input.work_provision_units
    {
        PROVIDER_LOAD_ERR_RESOURCE_PROVISION_EXCEEDED
    } else {
        validate_load_provider_admission(
            policy_input.request,
            expected_requirement_id,
            expected_target_profile,
        )
    }
}

pub fn validate_owned_provider_carrier(carrier: OwnedProviderCarrierCheck) -> u8 {
    if carrier.sealed_intrinsic_tag != SEALED_INTRINSIC_OWNED_PROVIDER_TAG {
        PROVIDER_CARRIER_ERR_NOT_OWNED_PROVIDER_INTRINSIC
    } else if carrier.is_copyable {
        PROVIDER_CARRIER_ERR_COPY_FORBIDDEN
    } else if carrier.is_zero_provisioned {
        PROVIDER_CARRIER_ERR_ZERO_INIT_FORBIDDEN
    } else if !carrier.constructed_by_load_provider {
        PROVIDER_CARRIER_ERR_DIRECT_CONSTRUCTION_FORBIDDEN
    } else if carrier.attempts_direct_field_access {
        PROVIDER_CARRIER_ERR_DIRECT_FIELD_ACCESS_FORBIDDEN
    } else if carrier.installed_era_pin == 0 {
        PROVIDER_CARRIER_ERR_MISSING_ERA_PIN
    } else {
        PROVIDER_CARRIER_OK
    }
}

#[inline]
const fn provider_has_active_loans(state: OwnedProviderCustodyState) -> bool {
    state.active_borrow_loans > 0 || state.active_extracted_callable_loans > 0
}

pub fn validate_owned_provider_custody_op(state: OwnedProviderCustodyState, operation: u8) -> u8 {
    match operation {
        PROVIDER_OP_GET_BORROW => {
            if state.installed_era_pin == 0 {
                PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
            } else {
                PROVIDER_CUSTODY_OK
            }
        }
        PROVIDER_OP_MOVE_TRANSFER => {
            if state.installed_era_pin == 0 {
                PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
            } else if provider_has_active_loans(state) {
                PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
            } else {
                PROVIDER_CUSTODY_OK
            }
        }
        PROVIDER_OP_REPLACE_OVERWRITE => {
            if state.installed_era_pin == 0 {
                PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
            } else if provider_has_active_loans(state) {
                PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
            } else if state.replacement_admission_status != PROVIDER_LOAD_OK {
                PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED
            } else {
                PROVIDER_CUSTODY_OK
            }
        }
        PROVIDER_OP_COPY_DUPLICATE => PROVIDER_CUSTODY_ERR_COPY_CANNOT_MINT_PIN,
        PROVIDER_OP_CHECKED_DUPLICATE => {
            if state.installed_era_pin == 0 {
                PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
            } else if state.checked_duplication_is_non_copy {
                PROVIDER_CUSTODY_OK
            } else {
                PROVIDER_CUSTODY_ERR_COPY_CANNOT_MINT_PIN
            }
        }
        PROVIDER_OP_RETIRE_ERA => {
            if state.installed_era_pin == 0 {
                PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
            } else if !provider_has_active_loans(state)
                && state.active_era_pins == 0
                && !state.foreign_or_leaked_retention
            {
                PROVIDER_CUSTODY_OK
            } else {
                PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT
            }
        }
        PROVIDER_OP_VIEW_BACKING => {
            if state.view_backing_detached_or_permanent
                || (state.installed_era_pin != 0 && state.view_linked_to_era_pin_input)
            {
                PROVIDER_CUSTODY_OK
            } else {
                PROVIDER_CUSTODY_ERR_VIEW_UNRETAINED_BACKING
            }
        }
        PROVIDER_OP_CUSTODY_TRANSFER => {
            if state.installed_era_pin == 0 {
                PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
            } else if provider_has_active_loans(state) {
                PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
            } else if state.custody_established_not_postcondition_only
                && state.receiver_acknowledgement_or_receipt
            {
                PROVIDER_CUSTODY_OK
            } else {
                PROVIDER_CUSTODY_ERR_UNESTABLISHED_TRANSFER
            }
        }
        _ => PROVIDER_CUSTODY_ERR_UNKNOWN_OPERATION,
    }
}
