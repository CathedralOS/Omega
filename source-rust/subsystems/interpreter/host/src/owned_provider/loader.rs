// BA1-04 runtime `ProviderLoader::load_provider` registry and boundary adapter.
//
// Matches `source/subsystems/interpreter/engine/owned_provider_boundary.omg`
// using single-threaded `Rc<RefCell<...>>` and flat `Vec` tables so the host
// crate remains lock-free and independent of hash-map nondeterminism.

use std::cell::RefCell;
use std::rc::Rc;

use access_admission::{
    CodePlacementPhase, InstallationAudience, InstallationProviderReport,
    RetirementCompletionFacts, executable_placement_id,
};
use access_vocabulary::extent_contracts::ExtentQualificationId;
use semantic_vocabulary::{
    BoundaryMachineId, CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue,
    ScalarType, StructuralTypeId,
};
use terminal_interpreter::{
    TerminalAggregateValue, TerminalEffect, TerminalEffectHandler, TerminalEffectMemory,
    TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature,
    TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryStructuralResultDeclaration,
    CrashCause, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape,
};

use crate::executable_installation::{
    HostExecutableInstallationError, HostExecutableInstallationRequest, HostExecutableReceiverGate,
    admit_host_executable_artifact, wx_mode_from_policy_tag,
};

use super::policy::{
    OwnedProviderCarrierCheck, OwnedProviderCustodyState, PROVIDER_CARRIER_OK,
    PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT, PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN,
    PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED, PROVIDER_CUSTODY_OK,
    PROVIDER_LOAD_ERR_FORGED_CONSTRUCTION_ORIGIN, PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH,
    PROVIDER_LOAD_ERR_PLACEMENT_INCOMPLETE, PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH,
    PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT, PROVIDER_LOAD_ERR_WX_UNSUPPORTED, PROVIDER_LOAD_OK,
    PROVIDER_OP_GET_BORROW, PROVIDER_OP_REPLACE_OVERWRITE, PROVIDER_OP_RETIRE_ERA,
    ProviderLoadPolicyInput, compute_provider_bytes_digest, validate_load_provider_policy,
    validate_owned_provider_carrier, validate_owned_provider_custody_op,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnedProviderCandidate {
    pub boundary_id: BoundaryMachineId,
    pub image_digest: [u8; 32],
    pub description_digest: [u8; 32],
    pub expected_requirement_id: u64,
    pub expected_target_profile: u8,
    pub exported_machine_id: u64,
    pub import_count: u64,
    pub obligation_count: u64,
    pub custody_count: u64,
    pub outgoing_count: u64,
    pub policy_input: ProviderLoadPolicyInput,
    pub carrier_check: OwnedProviderCarrierCheck,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnedProviderSlot {
    pub era_pin: u64,
    pub boundary_id: BoundaryMachineId,
    pub requirement_id: u64,
    pub target_profile: u8,
    pub exported_machine_id: u64,
    pub image_digest: [u8; 32],
    pub description_digest: [u8; 32],
    pub active_borrow_loans: u64,
    pub active_extracted_callable_loans: u64,
    pub retired: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderReplaceOutcome {
    pub status: u8,
    pub new_era_pin: u64,
    pub exported_machine_id: u64,
}

struct InstalledProviderEntry {
    slot: OwnedProviderSlot,
    placement: Option<HostExecutableReceiverGate>,
}

struct ProviderLoaderState {
    candidates: Vec<OwnedProviderCandidate>,
    slots: Vec<InstalledProviderEntry>,
    next_era_pin: u64,
}

impl Default for ProviderLoaderState {
    fn default() -> Self {
        Self {
            candidates: Vec::new(),
            slots: Vec::new(),
            next_era_pin: 1,
        }
    }
}

#[derive(Clone, Default)]
pub struct ProviderLoaderRegistry {
    state: Rc<RefCell<ProviderLoaderState>>,
}

impl ProviderLoaderRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_candidate(&self, candidate: OwnedProviderCandidate) {
        self.state.borrow_mut().candidates.push(candidate);
    }

    pub fn installed_count(&self) -> usize {
        self.state.borrow().slots.len()
    }

    pub fn slot_by_era_pin(&self, era_pin: u64) -> Option<OwnedProviderSlot> {
        let state = self.state.borrow();
        let index = find_slot_index(&state.slots, era_pin)?;
        Some(state.slots[index].slot)
    }

    pub fn placement_phase(&self, era_pin: u64) -> Option<CodePlacementPhase> {
        let state = self.state.borrow();
        let index = find_slot_index(&state.slots, era_pin)?;
        state.slots[index]
            .placement
            .as_ref()
            .map(|gate| gate.phase().clone())
    }

    pub fn load_provider(
        &self,
        boundary_id: BoundaryMachineId,
        image_bytes: &[u8],
        description_bytes: &[u8],
    ) -> Result<OwnedProviderSlot, u8> {
        if image_bytes.is_empty() || description_bytes.is_empty() {
            return Err(PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH);
        }
        let image_digest = compute_provider_bytes_digest(image_bytes);
        let description_digest = compute_provider_bytes_digest(description_bytes);
        let mut state = self.state.borrow_mut();
        let candidate = find_unique_candidate(
            &state.candidates,
            boundary_id,
            &image_digest,
            &description_digest,
        )
        .ok_or(PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH)?;
        let admission_status = admit_candidate(candidate);
        if admission_status != PROVIDER_LOAD_OK {
            return Err(admission_status);
        }
        install_admitted_slot(
            &mut state,
            candidate,
            image_bytes,
            description_digest,
            InstallationAudience::DormantOrLocal,
        )
    }

    pub fn begin_borrow(&self, era_pin: u64, extract_callable: bool) -> u8 {
        let mut state = self.state.borrow_mut();
        let Some(slot_index) = find_slot_index(&state.slots, era_pin) else {
            return PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN;
        };
        if state.slots[slot_index]
            .placement
            .as_ref()
            .is_some_and(HostExecutableReceiverGate::is_quarantined)
        {
            return PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT;
        }
        let status = validate_owned_provider_custody_op(
            slot_custody_state(state.slots[slot_index].slot, PROVIDER_LOAD_OK),
            PROVIDER_OP_GET_BORROW,
        );
        if status != PROVIDER_CUSTODY_OK {
            return status;
        }
        if let Some(gate) = state.slots[slot_index].placement.as_mut()
            && gate.pin_entry().is_err()
        {
            return PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN;
        }
        let slot = &mut state.slots[slot_index].slot;
        if extract_callable {
            slot.active_extracted_callable_loans =
                slot.active_extracted_callable_loans.saturating_add(1);
        } else {
            slot.active_borrow_loans = slot.active_borrow_loans.saturating_add(1);
        }
        PROVIDER_CUSTODY_OK
    }

    pub fn end_borrow(&self, era_pin: u64, extracted_callable: bool) -> bool {
        let mut state = self.state.borrow_mut();
        let Some(slot_index) = find_slot_index(&state.slots, era_pin) else {
            return false;
        };
        let entry = &mut state.slots[slot_index];
        let decremented = if extracted_callable {
            if entry.slot.active_extracted_callable_loans == 0 {
                false
            } else {
                entry.slot.active_extracted_callable_loans -= 1;
                true
            }
        } else if entry.slot.active_borrow_loans == 0 {
            false
        } else {
            entry.slot.active_borrow_loans -= 1;
            true
        };
        if decremented && let Some(gate) = entry.placement.as_mut() {
            let _ = gate.unpin_entry();
        }
        decremented
    }

    pub fn replace(
        &self,
        current_era_pin: u64,
        boundary_id: BoundaryMachineId,
        image_bytes: &[u8],
        description_bytes: &[u8],
    ) -> ProviderReplaceOutcome {
        let mut state = self.state.borrow_mut();
        let Some(old_slot_index) = find_slot_index(&state.slots, current_era_pin) else {
            return rejected_replace(PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN);
        };
        if state.slots[old_slot_index]
            .placement
            .as_ref()
            .is_some_and(HostExecutableReceiverGate::is_quarantined)
        {
            return rejected_replace(PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT);
        }
        let current_slot = state.slots[old_slot_index].slot;
        let pre_check = validate_owned_provider_custody_op(
            slot_custody_state(current_slot, PROVIDER_LOAD_OK),
            PROVIDER_OP_REPLACE_OVERWRITE,
        );
        if pre_check != PROVIDER_CUSTODY_OK {
            return rejected_replace(pre_check);
        }
        if image_bytes.is_empty() || description_bytes.is_empty() {
            return rejected_replace(PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED);
        }
        let image_digest = compute_provider_bytes_digest(image_bytes);
        let description_digest = compute_provider_bytes_digest(description_bytes);
        let Some(candidate) = find_unique_candidate(
            &state.candidates,
            boundary_id,
            &image_digest,
            &description_digest,
        ) else {
            return rejected_replace(PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED);
        };
        let admission_status = if candidate.expected_requirement_id == current_slot.requirement_id
            && candidate.expected_target_profile == current_slot.target_profile
        {
            admit_candidate(candidate)
        } else {
            PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH
        };
        let replace_check = validate_owned_provider_custody_op(
            slot_custody_state(current_slot, admission_status),
            PROVIDER_OP_REPLACE_OVERWRITE,
        );
        if replace_check != PROVIDER_CUSTODY_OK {
            return rejected_replace(replace_check);
        }
        let Ok(installed) = install_admitted_slot(
            &mut state,
            candidate,
            image_bytes,
            description_digest,
            InstallationAudience::ActiveExecutorReplacement,
        ) else {
            return rejected_replace(PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED);
        };
        if let Some(gate) = state.slots[old_slot_index].placement.take() {
            let retired_gate = match gate.retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            }) {
                Ok(retired) => retired,
                Err((quarantined, _)) => quarantined,
            };
            state.slots[old_slot_index].placement = Some(retired_gate);
        }
        state.slots[old_slot_index].slot.retired = true;
        ProviderReplaceOutcome {
            status: PROVIDER_CUSTODY_OK,
            new_era_pin: installed.era_pin,
            exported_machine_id: installed.exported_machine_id,
        }
    }

    pub fn retire(&self, era_pin: u64) -> u8 {
        let mut state = self.state.borrow_mut();
        let Some(slot_index) = find_slot_index(&state.slots, era_pin) else {
            return PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN;
        };
        if state.slots[slot_index]
            .placement
            .as_ref()
            .is_some_and(HostExecutableReceiverGate::is_quarantined)
        {
            return PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT;
        }
        let status = validate_owned_provider_custody_op(
            slot_custody_state(state.slots[slot_index].slot, PROVIDER_LOAD_OK),
            PROVIDER_OP_RETIRE_ERA,
        );
        if status != PROVIDER_CUSTODY_OK {
            return status;
        }
        if let Some(gate) = state.slots[slot_index].placement.take() {
            match gate.retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            }) {
                Ok(retired) => {
                    state.slots[slot_index].placement = Some(retired);
                }
                Err((quarantined, _)) => {
                    state.slots[slot_index].placement = Some(quarantined);
                    return PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT;
                }
            }
        }
        state.slots[slot_index].slot.retired = true;
        PROVIDER_CUSTODY_OK
    }

    /// Attempt to retire an installed provider's `CodePlacement` using explicit
    /// provider completion facts. Incomplete drains or active borrows/pins
    /// transition the placement to `Quarantined` without reclaiming address
    /// space.
    pub fn retire_placement_with_facts(
        &self,
        era_pin: u64,
        facts: RetirementCompletionFacts,
    ) -> Result<(), HostExecutableInstallationError> {
        let mut state = self.state.borrow_mut();
        let Some(slot_index) = find_slot_index(&state.slots, era_pin) else {
            return Err(HostExecutableInstallationError::InvalidPhaseTransition);
        };
        let Some(gate) = state.slots[slot_index].placement.take() else {
            return Err(HostExecutableInstallationError::InvalidPhaseTransition);
        };
        match gate.retire(facts) {
            Ok(retired) => {
                state.slots[slot_index].placement = Some(retired);
                state.slots[slot_index].slot.retired = true;
                Ok(())
            }
            Err((quarantined, error)) => {
                state.slots[slot_index].placement = Some(quarantined);
                Err(error)
            }
        }
    }
}

const fn rejected_replace(status: u8) -> ProviderReplaceOutcome {
    ProviderReplaceOutcome {
        status,
        new_era_pin: 0,
        exported_machine_id: 0,
    }
}

fn find_slot_index(slots: &[InstalledProviderEntry], era_pin: u64) -> Option<usize> {
    if era_pin == 0 {
        return None;
    }
    slots.iter().position(|entry| entry.slot.era_pin == era_pin)
}

fn find_unique_candidate(
    candidates: &[OwnedProviderCandidate],
    boundary_id: BoundaryMachineId,
    image_digest: &[u8; 32],
    description_digest: &[u8; 32],
) -> Option<OwnedProviderCandidate> {
    let mut matched: Option<OwnedProviderCandidate> = None;
    for candidate in candidates {
        if candidate.boundary_id == boundary_id
            && candidate.image_digest == *image_digest
            && candidate.description_digest == *description_digest
        {
            if matched.is_some() {
                return None;
            }
            matched = Some(*candidate);
        }
    }
    matched
}

fn admit_candidate(candidate: OwnedProviderCandidate) -> u8 {
    let obligations_zero = candidate.import_count == 0
        && candidate.obligation_count == 0
        && candidate.custody_count == 0
        && candidate.outgoing_count == 0;
    if !obligations_zero || candidate.exported_machine_id == 0 {
        return PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT;
    }
    let policy_status = validate_load_provider_policy(
        candidate.policy_input,
        candidate.expected_requirement_id,
        candidate.expected_target_profile,
    );
    if policy_status != PROVIDER_LOAD_OK {
        return policy_status;
    }
    if validate_owned_provider_carrier(candidate.carrier_check) == PROVIDER_CARRIER_OK {
        PROVIDER_LOAD_OK
    } else {
        PROVIDER_LOAD_ERR_FORGED_CONSTRUCTION_ORIGIN
    }
}

fn install_admitted_slot(
    state: &mut ProviderLoaderState,
    candidate: OwnedProviderCandidate,
    image_bytes: &[u8],
    description_digest: [u8; 32],
    audience: InstallationAudience,
) -> Result<OwnedProviderSlot, u8> {
    let era_pin = state.next_era_pin;
    if era_pin == 0 {
        return Err(PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT);
    }
    let next_era_pin = era_pin
        .checked_add(1)
        .ok_or(PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT)?;
    let qualification_id = ExtentQualificationId::from_normalized_identity(era_pin)
        .map_err(|_| PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT)?;
    let placement_id =
        executable_placement_id(era_pin).map_err(|_| PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT)?;
    let admitted = admit_host_executable_artifact(
        qualification_id,
        image_bytes,
        description_digest,
        0,
        placement_id,
    )
    .map_err(|_| PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH)?;
    let wx_mode = wx_mode_from_policy_tag(candidate.policy_input.request.wx_mode);
    let placement = HostExecutableReceiverGate::install_from_admitted_bytes(
        HostExecutableInstallationRequest {
            placement_id,
            capacity_bytes: image_bytes.len() as u64,
            provider_report: InstallationProviderReport {
                wx_mode,
                audience,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            },
        },
        &admitted,
        image_bytes,
        image_bytes,
    )
    .map_err(|error| match error {
        HostExecutableInstallationError::UnsupportedWriteXorExecute => {
            PROVIDER_LOAD_ERR_WX_UNSUPPORTED
        }
        HostExecutableInstallationError::FinalBytesDigestMismatch
        | HostExecutableInstallationError::EmptyArtifactBytes
        | HostExecutableInstallationError::ZeroEvidenceDigest
        | HostExecutableInstallationError::EmptyMaterializedBytes => {
            PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH
        }
        HostExecutableInstallationError::ZeroCapacity
        | HostExecutableInstallationError::MutatedArtifact
        | HostExecutableInstallationError::PlacementMismatch
        | HostExecutableInstallationError::FootprintExceedsCapacity
        | HostExecutableInstallationError::InvalidPhaseTransition
        | HostExecutableInstallationError::MissingAudienceVisibilityOrQuiescence
        | HostExecutableInstallationError::QuarantinedOnIncompleteDrain
        | HostExecutableInstallationError::PlacementQuarantined
        | HostExecutableInstallationError::NoActiveEntryPins
        | HostExecutableInstallationError::OsPlacement(_) => PROVIDER_LOAD_ERR_PLACEMENT_INCOMPLETE,
    })?;
    let slot = OwnedProviderSlot {
        era_pin,
        boundary_id: candidate.boundary_id,
        requirement_id: candidate.expected_requirement_id,
        target_profile: candidate.expected_target_profile,
        exported_machine_id: candidate.exported_machine_id,
        image_digest: candidate.image_digest,
        description_digest: candidate.description_digest,
        active_borrow_loans: 0,
        active_extracted_callable_loans: 0,
        retired: false,
    };
    state.slots.push(InstalledProviderEntry {
        slot,
        placement: Some(placement),
    });
    state.next_era_pin = next_era_pin;
    Ok(slot)
}

fn slot_custody_state(
    slot: OwnedProviderSlot,
    replacement_admission_status: u8,
) -> OwnedProviderCustodyState {
    let active_era = if slot.retired { 0 } else { slot.era_pin };
    let active_pins = if slot.retired {
        0
    } else {
        slot.active_borrow_loans
            .saturating_add(slot.active_extracted_callable_loans)
    };
    OwnedProviderCustodyState {
        installed_era_pin: active_era,
        active_borrow_loans: slot.active_borrow_loans,
        active_extracted_callable_loans: slot.active_extracted_callable_loans,
        active_era_pins: active_pins,
        foreign_or_leaked_retention: false,
        replacement_admission_status,
        checked_duplication_is_non_copy: false,
        view_backing_detached_or_permanent: false,
        view_linked_to_era_pin_input: true,
        custody_established_not_postcondition_only: true,
        receiver_acknowledgement_or_receipt: true,
    }
}

fn lookup_structural_type(
    structural_types: &[StructuralTypeDeclaration],
    target_id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    structural_types.iter().find(|decl| decl.id == target_id)
}

fn live_record_fields(
    declaration: &StructuralTypeDeclaration,
) -> Option<Vec<&StructuralFieldDeclaration>> {
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    Some(
        fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect(),
    )
}

fn is_unsigned_64_scalar_field(field: &StructuralFieldDeclaration) -> bool {
    matches!(
        field.field_type,
        StructuralFieldType::Scalar(ScalarType::Integer(carrier))
            if carrier.bits() == Some(64)
                && !carrier.is_address()
                && carrier.sign() == IntegerSign::Unsigned
    )
}

fn u64_scalar(value: u64) -> TerminalScalarValue {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type");
    TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    }
}

/// Host import adapter for `ProviderLoader::load_provider`.
///
/// Refuses contained execution because provider loading requires trusted host
/// admission and verified component custody.
pub struct ProviderLoaderImport {
    boundary: BoundaryMachineId,
    signature: TerminalImportSignature,
    provider_type: StructuralTypeId,
    operations_path: Vec<CanonicalStructuralPathSegment>,
    handle_path: Vec<CanonicalStructuralPathSegment>,
    registry: ProviderLoaderRegistry,
}

impl ProviderLoaderImport {
    pub fn new(
        declaration: &BoundaryMachineDeclaration,
        structural_types: &[StructuralTypeDeclaration],
        registry: ProviderLoaderRegistry,
    ) -> Result<Self, String> {
        if !declaration.scalar_parameters.is_empty() {
            return Err("ProviderLoader::load_provider expects no scalar parameters".into());
        }
        if declaration.structural_parameters.len() != 2 {
            return Err(
                "ProviderLoader::load_provider expects image and description byte views".into(),
            );
        }
        for parameter in &declaration.structural_parameters {
            if parameter.access != StructuralAccess::SharedBorrow {
                return Err("ProviderLoader::load_provider inputs must be shared borrows".into());
            }
            let Some(param_type) =
                lookup_structural_type(structural_types, parameter.structural_type)
            else {
                return Err("ProviderLoader::load_provider input structural type missing".into());
            };
            let StructuralTypeShape::ByteSequence(carrier) = &param_type.shape else {
                return Err("ProviderLoader::load_provider inputs must be byte sequences".into());
            };
            if !carrier.is_shared_readable_view() {
                return Err(
                    "ProviderLoader::load_provider inputs must be shared readable byte views"
                        .into(),
                );
            }
        }
        let BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type: provider_type,
            ..
        }) = &declaration.result
        else {
            return Err("ProviderLoader::load_provider must return Provider<R>".into());
        };
        let outer = lookup_structural_type(structural_types, *provider_type)
            .ok_or("Provider<R> structural declaration missing")?;
        let outer_fields = live_record_fields(outer).ok_or("Provider<R> must be a record type")?;
        let [storage_field] = outer_fields.as_slice() else {
            return Err("Provider<R> must contain a single live storage field".into());
        };
        let StructuralFieldType::Structural(storage_type_id) = storage_field.field_type else {
            return Err("Provider<R>.storage must be a structural record".into());
        };
        let storage = lookup_structural_type(structural_types, storage_type_id)
            .ok_or("ProviderStorage<R> structural declaration missing")?;
        let storage_fields =
            live_record_fields(storage).ok_or("ProviderStorage<R> must be a record type")?;
        let [operations_field, installation_field] = storage_fields.as_slice() else {
            return Err(
                "ProviderStorage<R> must contain operations and installation fields".into(),
            );
        };
        if !is_unsigned_64_scalar_field(operations_field) {
            return Err("ProviderStorage<R>.operations must be u64".into());
        }
        let StructuralFieldType::Structural(installation_type_id) = installation_field.field_type
        else {
            return Err("ProviderStorage<R>.installation must be a structural record".into());
        };
        let installation = lookup_structural_type(structural_types, installation_type_id)
            .ok_or("ProviderInstallation structural declaration missing")?;
        let installation_fields =
            live_record_fields(installation).ok_or("ProviderInstallation must be a record type")?;
        let [handle_field] = installation_fields.as_slice() else {
            return Err("ProviderInstallation must contain a single live handle field".into());
        };
        if !is_unsigned_64_scalar_field(handle_field) {
            return Err("ProviderInstallation.handle must be u64".into());
        }
        Ok(Self {
            boundary: declaration.id,
            signature: TerminalImportSignature::from(declaration),
            provider_type: *provider_type,
            operations_path: vec![
                CanonicalStructuralPathSegment::Field(storage_field.id),
                CanonicalStructuralPathSegment::Field(operations_field.id),
            ],
            handle_path: vec![
                CanonicalStructuralPathSegment::Field(storage_field.id),
                CanonicalStructuralPathSegment::Field(installation_field.id),
                CanonicalStructuralPathSegment::Field(handle_field.id),
            ],
            registry,
        })
    }
}

impl TerminalImportAdapter for ProviderLoaderImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        false
    }
}

impl TerminalEffectHandler for ProviderLoaderImport {
    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        memory.require_empty()?;
        match effect {
            TerminalEffect::BoundaryCall {
                site,
                arguments,
                structural_arguments,
                byte_sequence_arguments,
                result,
                ..
            } => {
                if site.boundary != self.boundary
                    || !arguments.is_empty()
                    || structural_arguments.len() != 2
                    || byte_sequence_arguments.len() != 2
                    || *result != self.signature.result
                {
                    return Err(TerminalEffectRejection::new(
                        "ProviderLoader::load_provider call shape does not match its signature",
                    ));
                }
                let (Some(image_bytes), Some(description_bytes)) = (
                    byte_sequence_arguments[0].as_deref(),
                    byte_sequence_arguments[1].as_deref(),
                ) else {
                    return Ok(TerminalEffectResult::Crash(CrashCause::Trap));
                };
                match self
                    .registry
                    .load_provider(site.boundary, image_bytes, description_bytes)
                {
                    Ok(slot) => Ok(TerminalEffectResult::Aggregate(
                        TerminalAggregateValue::from_scalars(
                            self.provider_type,
                            None,
                            vec![
                                (
                                    self.operations_path.clone(),
                                    u64_scalar(slot.exported_machine_id),
                                ),
                                (self.handle_path.clone(), u64_scalar(slot.era_pin)),
                            ],
                        ),
                    )),
                    Err(_status) => Ok(TerminalEffectResult::Crash(CrashCause::Trap)),
                }
            }
            TerminalEffect::MemoryFence { .. }
            | TerminalEffect::ComponentCall { .. }
            | TerminalEffect::PortWrite { .. } => Err(TerminalEffectRejection::new(
                "ProviderLoader::load_provider only accepts boundary calls",
            )),
        }
    }
}
