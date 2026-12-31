// Exhaustive positive and fail-closed negative twin tests for BA1-04
// (`ProviderLoader::load_provider` policy, sealing, custody, and end-to-end
// `TerminalInstance` boundary dispatch).

use std::sync::Arc;

use semantic_vocabulary::{
    BlockId, BoundaryCompletion, BoundaryMachineId, CanonicalStructuralPathSegment, ContractId,
    CrashCause, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId, PlaceId,
    ScalarType, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
};
use terminal_codec::{CanonicalTerminalArtifact, build_identity_optimization_execution_record};
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalExecutionResult, TerminalExecutionStatus,
    TerminalInstantiation, TerminalObservationRoot, TerminalProgram, TerminalRuntimeSupplyRequest,
    TerminalStorageContents, TerminalStorageObservationValue, TerminalStructuralContents,
    TerminalStructuralInputs, TerminalStructuralValue,
};
use terminal_psi::{
    BindingRelevance, Block, BoundaryDeclarationRole, BoundaryMachineDeclaration,
    BoundaryMachineResult, BoundaryParameterKind, BoundaryRequirementKind,
    BoundaryStructuralResultDeclaration, ByteSequenceCarrier, CrashRouteBucket, CrashRouteGuard,
    MachineContract, NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
    RegisterTargetApplicability, StructuralAccess, StructuralArgument, StructuralFieldDeclaration,
    StructuralFieldType, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralResultDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    TerminalIdentityTableBuilder, TerminalMachine, TerminalMachineResult, TerminalModule,
    Terminator,
};

use super::loader::{OwnedProviderCandidate, ProviderLoaderImport, ProviderLoaderRegistry};
use super::policy::{
    OwnedProviderCarrierCheck, OwnedProviderCustodyState, PLACEMENT_FROZEN_RO_NO_EXEC,
    PLACEMENT_INSTALLED_RX, PROVIDER_CARRIER_ERR_COPY_FORBIDDEN,
    PROVIDER_CARRIER_ERR_DIRECT_CONSTRUCTION_FORBIDDEN,
    PROVIDER_CARRIER_ERR_DIRECT_FIELD_ACCESS_FORBIDDEN, PROVIDER_CARRIER_ERR_MISSING_ERA_PIN,
    PROVIDER_CARRIER_ERR_NOT_OWNED_PROVIDER_INTRINSIC, PROVIDER_CARRIER_ERR_ZERO_INIT_FORBIDDEN,
    PROVIDER_CARRIER_OK, PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN,
    PROVIDER_CUSTODY_ERR_COPY_CANNOT_MINT_PIN, PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT,
    PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN, PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED,
    PROVIDER_CUSTODY_ERR_UNESTABLISHED_TRANSFER, PROVIDER_CUSTODY_ERR_UNKNOWN_OPERATION,
    PROVIDER_CUSTODY_ERR_VIEW_UNRETAINED_BACKING, PROVIDER_CUSTODY_OK,
    PROVIDER_LOAD_ERR_EXCLUSION_DROPPED, PROVIDER_LOAD_ERR_FORGED_CONSTRUCTION_ORIGIN,
    PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH, PROVIDER_LOAD_ERR_MISSING_ERA_PIN,
    PROVIDER_LOAD_ERR_NATIVE_PLACEMENT_UNAUTHORIZED, PROVIDER_LOAD_ERR_PLACEMENT_INCOMPLETE,
    PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH, PROVIDER_LOAD_ERR_REQUIREMENT_NOT_MATERIALIZABLE,
    PROVIDER_LOAD_ERR_RESOURCE_PROVISION_EXCEEDED, PROVIDER_LOAD_ERR_TARGET_MISMATCH,
    PROVIDER_LOAD_ERR_UNACCOUNTED_STAGED_RESOURCES, PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT,
    PROVIDER_LOAD_ERR_WX_UNSUPPORTED, PROVIDER_LOAD_OK, PROVIDER_OP_CHECKED_DUPLICATE,
    PROVIDER_OP_COPY_DUPLICATE, PROVIDER_OP_CUSTODY_TRANSFER, PROVIDER_OP_GET_BORROW,
    PROVIDER_OP_MOVE_TRANSFER, PROVIDER_OP_REPLACE_OVERWRITE, PROVIDER_OP_RETIRE_ERA,
    PROVIDER_OP_VIEW_BACKING, PROVIDER_ORIGIN_COPIED_QUALIFICATION,
    PROVIDER_ORIGIN_DISPLAY_NAME_MATCH, PROVIDER_ORIGIN_LOAD_PROVIDER,
    PROVIDER_ORIGIN_RAW_CODE_ADDRESS, PROVIDER_ORIGIN_STRUCT_LITERAL,
    PROVIDER_ORIGIN_ZERO_PROVISIONED, ProviderLoadPolicyInput, ProviderLoadRequest,
    SEALED_INTRINSIC_OWNED_PROVIDER_TAG, WX_CONVENTION_ONLY, WX_HARDWARE_ENFORCED, WX_UNSUPPORTED,
    compute_provider_bytes_digest, validate_load_provider_admission, validate_load_provider_policy,
    validate_owned_provider_carrier, validate_owned_provider_custody_op,
};

fn valid_request(requirement_id: u64, target_profile: u8) -> ProviderLoadRequest {
    ProviderLoadRequest {
        verified_component_admitted: true,
        description_image_digest: 777,
        actual_image_digest: 777,
        exported_requirement_id: requirement_id,
        target_profile,
        placement_phase: PLACEMENT_INSTALLED_RX,
        wx_mode: WX_HARDWARE_ENFORCED,
        installed_era_pin: 1,
        policy_admits_imports: true,
    }
}

fn valid_policy(requirement_id: u64, target_profile: u8) -> ProviderLoadPolicyInput {
    ProviderLoadPolicyInput {
        request: valid_request(requirement_id, target_profile),
        construction_origin: PROVIDER_ORIGIN_LOAD_PROVIDER,
        requirement_closed_materializable: true,
        exclusions_preserved: true,
        reuses_weaker_policy_receipt: false,
        stack_demand_bytes: 1024,
        stack_provision_bytes: 4096,
        work_demand_units: 100,
        work_provision_units: 1000,
        uses_native_placement: false,
        native_placement_authorized: false,
        staged_resources_accounted: true,
    }
}

fn valid_carrier() -> OwnedProviderCarrierCheck {
    OwnedProviderCarrierCheck {
        sealed_intrinsic_tag: SEALED_INTRINSIC_OWNED_PROVIDER_TAG,
        is_copyable: false,
        is_zero_provisioned: false,
        constructed_by_load_provider: true,
        attempts_direct_field_access: false,
        installed_era_pin: 1,
    }
}

fn valid_custody_state() -> OwnedProviderCustodyState {
    OwnedProviderCustodyState {
        installed_era_pin: 1,
        active_borrow_loans: 0,
        active_extracted_callable_loans: 0,
        active_era_pins: 0,
        foreign_or_leaked_retention: false,
        replacement_admission_status: PROVIDER_LOAD_OK,
        checked_duplication_is_non_copy: true,
        view_backing_detached_or_permanent: false,
        view_linked_to_era_pin_input: true,
        custody_established_not_postcondition_only: true,
        receiver_acknowledgement_or_receipt: true,
    }
}

fn make_valid_candidate(
    boundary_id: BoundaryMachineId,
    image_bytes: &[u8],
    description_bytes: &[u8],
    requirement_id: u64,
    target_profile: u8,
    exported_machine_id: u64,
) -> OwnedProviderCandidate {
    OwnedProviderCandidate {
        boundary_id,
        image_digest: compute_provider_bytes_digest(image_bytes),
        description_digest: compute_provider_bytes_digest(description_bytes),
        expected_requirement_id: requirement_id,
        expected_target_profile: target_profile,
        exported_machine_id,
        import_count: 0,
        obligation_count: 0,
        custody_count: 0,
        outgoing_count: 0,
        policy_input: valid_policy(requirement_id, target_profile),
        carrier_check: valid_carrier(),
    }
}

#[test]
fn provider_load_policy_and_admission_twins_cover_all_error_codes() {
    assert_eq!(
        validate_load_provider_policy(valid_policy(901, 1), 901, 1),
        PROVIDER_LOAD_OK
    );

    let mut convention_wx = valid_request(901, 1);
    convention_wx.wx_mode = WX_CONVENTION_ONLY;
    assert_eq!(
        validate_load_provider_admission(convention_wx, 901, 1),
        PROVIDER_LOAD_OK
    );

    let mut unverified = valid_request(901, 1);
    unverified.verified_component_admitted = false;
    assert_eq!(
        validate_load_provider_admission(unverified, 901, 1),
        PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT
    );
    let mut denied_imports = valid_request(901, 1);
    denied_imports.policy_admits_imports = false;
    assert_eq!(
        validate_load_provider_admission(denied_imports, 901, 1),
        PROVIDER_LOAD_ERR_UNVERIFIED_COMPONENT
    );

    let mut zero_digest = valid_request(901, 1);
    zero_digest.description_image_digest = 0;
    assert_eq!(
        validate_load_provider_admission(zero_digest, 901, 1),
        PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH
    );
    let mut mismatch_digest = valid_request(901, 1);
    mismatch_digest.actual_image_digest = 778;
    assert_eq!(
        validate_load_provider_admission(mismatch_digest, 901, 1),
        PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH
    );

    assert_eq!(
        validate_load_provider_admission(valid_request(901, 1), 0, 1),
        PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH
    );
    assert_eq!(
        validate_load_provider_admission(valid_request(901, 1), 902, 1),
        PROVIDER_LOAD_ERR_REQUIREMENT_MISMATCH
    );
    assert_eq!(
        validate_load_provider_admission(valid_request(901, 1), 901, 2),
        PROVIDER_LOAD_ERR_TARGET_MISMATCH
    );

    let mut incomplete_placement = valid_request(901, 1);
    incomplete_placement.placement_phase = PLACEMENT_FROZEN_RO_NO_EXEC;
    assert_eq!(
        validate_load_provider_admission(incomplete_placement, 901, 1),
        PROVIDER_LOAD_ERR_PLACEMENT_INCOMPLETE
    );

    let mut unsupported_wx = valid_request(901, 1);
    unsupported_wx.wx_mode = WX_UNSUPPORTED;
    assert_eq!(
        validate_load_provider_admission(unsupported_wx, 901, 1),
        PROVIDER_LOAD_ERR_WX_UNSUPPORTED
    );

    let mut missing_pin = valid_request(901, 1);
    missing_pin.installed_era_pin = 0;
    assert_eq!(
        validate_load_provider_admission(missing_pin, 901, 1),
        PROVIDER_LOAD_ERR_MISSING_ERA_PIN
    );

    let mut dropped_exclusion = valid_policy(901, 1);
    dropped_exclusion.exclusions_preserved = false;
    assert_eq!(
        validate_load_provider_policy(dropped_exclusion, 901, 1),
        PROVIDER_LOAD_ERR_EXCLUSION_DROPPED
    );
    let mut weaker_receipt = valid_policy(901, 1);
    weaker_receipt.reuses_weaker_policy_receipt = true;
    assert_eq!(
        validate_load_provider_policy(weaker_receipt, 901, 1),
        PROVIDER_LOAD_ERR_EXCLUSION_DROPPED
    );

    let mut stack_exceeded = valid_policy(901, 1);
    stack_exceeded.stack_demand_bytes = 5000;
    assert_eq!(
        validate_load_provider_policy(stack_exceeded, 901, 1),
        PROVIDER_LOAD_ERR_RESOURCE_PROVISION_EXCEEDED
    );
    let mut work_exceeded = valid_policy(901, 1);
    work_exceeded.work_demand_units = 2000;
    assert_eq!(
        validate_load_provider_policy(work_exceeded, 901, 1),
        PROVIDER_LOAD_ERR_RESOURCE_PROVISION_EXCEEDED
    );

    let mut unauthorized_native = valid_policy(901, 1);
    unauthorized_native.uses_native_placement = true;
    assert_eq!(
        validate_load_provider_policy(unauthorized_native, 901, 1),
        PROVIDER_LOAD_ERR_NATIVE_PLACEMENT_UNAUTHORIZED
    );
    let mut authorized_native = unauthorized_native;
    authorized_native.native_placement_authorized = true;
    assert_eq!(
        validate_load_provider_policy(authorized_native, 901, 1),
        PROVIDER_LOAD_OK
    );

    let mut non_materializable = valid_policy(901, 1);
    non_materializable.requirement_closed_materializable = false;
    assert_eq!(
        validate_load_provider_policy(non_materializable, 901, 1),
        PROVIDER_LOAD_ERR_REQUIREMENT_NOT_MATERIALIZABLE
    );

    for forged_origin in [
        PROVIDER_ORIGIN_STRUCT_LITERAL,
        PROVIDER_ORIGIN_ZERO_PROVISIONED,
        PROVIDER_ORIGIN_RAW_CODE_ADDRESS,
        PROVIDER_ORIGIN_COPIED_QUALIFICATION,
        PROVIDER_ORIGIN_DISPLAY_NAME_MATCH,
    ] {
        let mut forged = valid_policy(901, 1);
        forged.construction_origin = forged_origin;
        assert_eq!(
            validate_load_provider_policy(forged, 901, 1),
            PROVIDER_LOAD_ERR_FORGED_CONSTRUCTION_ORIGIN
        );
    }

    let mut unaccounted = valid_policy(901, 1);
    unaccounted.staged_resources_accounted = false;
    assert_eq!(
        validate_load_provider_policy(unaccounted, 901, 1),
        PROVIDER_LOAD_ERR_UNACCOUNTED_STAGED_RESOURCES
    );
}

#[test]
fn provider_carrier_and_custody_twins_match_authoritative_spec() {
    assert_eq!(
        validate_owned_provider_carrier(valid_carrier()),
        PROVIDER_CARRIER_OK
    );
    let mut bad_tag = valid_carrier();
    bad_tag.sealed_intrinsic_tag = 19;
    assert_eq!(
        validate_owned_provider_carrier(bad_tag),
        PROVIDER_CARRIER_ERR_NOT_OWNED_PROVIDER_INTRINSIC
    );
    let mut copyable = valid_carrier();
    copyable.is_copyable = true;
    assert_eq!(
        validate_owned_provider_carrier(copyable),
        PROVIDER_CARRIER_ERR_COPY_FORBIDDEN
    );
    let mut zeroed = valid_carrier();
    zeroed.is_zero_provisioned = true;
    assert_eq!(
        validate_owned_provider_carrier(zeroed),
        PROVIDER_CARRIER_ERR_ZERO_INIT_FORBIDDEN
    );
    let mut direct_ctor = valid_carrier();
    direct_ctor.constructed_by_load_provider = false;
    assert_eq!(
        validate_owned_provider_carrier(direct_ctor),
        PROVIDER_CARRIER_ERR_DIRECT_CONSTRUCTION_FORBIDDEN
    );
    let mut direct_field = valid_carrier();
    direct_field.attempts_direct_field_access = true;
    assert_eq!(
        validate_owned_provider_carrier(direct_field),
        PROVIDER_CARRIER_ERR_DIRECT_FIELD_ACCESS_FORBIDDEN
    );
    let mut no_pin = valid_carrier();
    no_pin.installed_era_pin = 0;
    assert_eq!(
        validate_owned_provider_carrier(no_pin),
        PROVIDER_CARRIER_ERR_MISSING_ERA_PIN
    );

    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_GET_BORROW),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_MOVE_TRANSFER),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_REPLACE_OVERWRITE),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_COPY_DUPLICATE),
        PROVIDER_CUSTODY_ERR_COPY_CANNOT_MINT_PIN
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_CHECKED_DUPLICATE),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_RETIRE_ERA),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_VIEW_BACKING),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), PROVIDER_OP_CUSTODY_TRANSFER),
        PROVIDER_CUSTODY_OK
    );
    assert_eq!(
        validate_owned_provider_custody_op(valid_custody_state(), 99),
        PROVIDER_CUSTODY_ERR_UNKNOWN_OPERATION
    );

    let mut missing_era = valid_custody_state();
    missing_era.installed_era_pin = 0;
    for op in [
        PROVIDER_OP_GET_BORROW,
        PROVIDER_OP_MOVE_TRANSFER,
        PROVIDER_OP_REPLACE_OVERWRITE,
        PROVIDER_OP_CHECKED_DUPLICATE,
        PROVIDER_OP_RETIRE_ERA,
        PROVIDER_OP_CUSTODY_TRANSFER,
    ] {
        assert_eq!(
            validate_owned_provider_custody_op(missing_era, op),
            PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
        );
    }

    // Authoritative op 6 (`wiki/spec/` + `fixed_image.omg`): detached/permanent
    // backing stays retained even when `installed_era_pin == 0`.
    let mut detached_without_pin = valid_custody_state();
    detached_without_pin.installed_era_pin = 0;
    detached_without_pin.view_backing_detached_or_permanent = true;
    detached_without_pin.view_linked_to_era_pin_input = false;
    assert_eq!(
        validate_owned_provider_custody_op(detached_without_pin, PROVIDER_OP_VIEW_BACKING),
        PROVIDER_CUSTODY_OK
    );
    let mut unretained_view = valid_custody_state();
    unretained_view.view_backing_detached_or_permanent = false;
    unretained_view.view_linked_to_era_pin_input = false;
    assert_eq!(
        validate_owned_provider_custody_op(unretained_view, PROVIDER_OP_VIEW_BACKING),
        PROVIDER_CUSTODY_ERR_VIEW_UNRETAINED_BACKING
    );

    // Authoritative op 7 (`fixed_image.omg`): active borrow or extracted callable
    // loans block custody transfer before checking receipt establishment.
    let mut borrow_loan = valid_custody_state();
    borrow_loan.active_borrow_loans = 1;
    assert_eq!(
        validate_owned_provider_custody_op(borrow_loan, PROVIDER_OP_MOVE_TRANSFER),
        PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
    );
    assert_eq!(
        validate_owned_provider_custody_op(borrow_loan, PROVIDER_OP_REPLACE_OVERWRITE),
        PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
    );
    assert_eq!(
        validate_owned_provider_custody_op(borrow_loan, PROVIDER_OP_RETIRE_ERA),
        PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT
    );
    assert_eq!(
        validate_owned_provider_custody_op(borrow_loan, PROVIDER_OP_CUSTODY_TRANSFER),
        PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
    );

    let mut extracted_loan = valid_custody_state();
    extracted_loan.active_extracted_callable_loans = 1;
    assert_eq!(
        validate_owned_provider_custody_op(extracted_loan, PROVIDER_OP_CUSTODY_TRANSFER),
        PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN
    );

    let mut bad_replacement = valid_custody_state();
    bad_replacement.replacement_admission_status = PROVIDER_LOAD_ERR_EXCLUSION_DROPPED;
    assert_eq!(
        validate_owned_provider_custody_op(bad_replacement, PROVIDER_OP_REPLACE_OVERWRITE),
        PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED
    );

    let mut copy_checked = valid_custody_state();
    copy_checked.checked_duplication_is_non_copy = false;
    assert_eq!(
        validate_owned_provider_custody_op(copy_checked, PROVIDER_OP_CHECKED_DUPLICATE),
        PROVIDER_CUSTODY_ERR_COPY_CANNOT_MINT_PIN
    );

    let mut unestablished = valid_custody_state();
    unestablished.custody_established_not_postcondition_only = false;
    assert_eq!(
        validate_owned_provider_custody_op(unestablished, PROVIDER_OP_CUSTODY_TRANSFER),
        PROVIDER_CUSTODY_ERR_UNESTABLISHED_TRANSFER
    );
    let mut no_receipt = valid_custody_state();
    no_receipt.receiver_acknowledgement_or_receipt = false;
    assert_eq!(
        validate_owned_provider_custody_op(no_receipt, PROVIDER_OP_CUSTODY_TRANSFER),
        PROVIDER_CUSTODY_ERR_UNESTABLISHED_TRANSFER
    );

    let payload = b"PSITERM-PROVIDER-IMAGE-DIGEST-CHECK";
    assert_eq!(
        compute_provider_bytes_digest(payload),
        wire::digest_encoder::content_identity(payload)
    );
}

#[test]
fn registry_enforces_uniqueness_custody_replace_and_once_only_retire() {
    let boundary = BoundaryMachineId::new(1).unwrap();
    let image_a = b"PROVIDER-IMAGE-ONE";
    let desc_a = b"PROVIDER-DESC-ONE";
    let image_b = b"PROVIDER-IMAGE-TWO";
    let desc_b = b"PROVIDER-DESC-TWO";

    let registry = ProviderLoaderRegistry::new();
    assert_eq!(
        registry.load_provider(boundary, b"", desc_a),
        Err(PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH)
    );
    assert_eq!(
        registry.load_provider(boundary, image_a, b""),
        Err(PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH)
    );

    let cand_a = make_valid_candidate(boundary, image_a, desc_a, 901, 1, 444);
    let cand_b = make_valid_candidate(boundary, image_b, desc_b, 901, 1, 555);
    registry.register_candidate(cand_a);
    registry.register_candidate(cand_b);

    let installed = registry.load_provider(boundary, image_a, desc_a).unwrap();
    assert_eq!(installed.era_pin, 1);
    assert_eq!(installed.exported_machine_id, 444);

    // Duplicate registration fails closed.
    let dup_registry = ProviderLoaderRegistry::new();
    dup_registry.register_candidate(cand_a);
    dup_registry.register_candidate(cand_a);
    assert_eq!(
        dup_registry.load_provider(boundary, image_a, desc_a),
        Err(PROVIDER_LOAD_ERR_IMAGE_BINDING_MISMATCH)
    );

    // Borrow + extracted callable loans block replacement and retirement.
    assert_eq!(registry.begin_borrow(1, false), PROVIDER_CUSTODY_OK);
    assert_eq!(registry.begin_borrow(1, true), PROVIDER_CUSTODY_OK);
    let blocked = registry.replace(1, boundary, image_b, desc_b);
    assert_eq!(blocked.status, PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN);
    assert_eq!(blocked.new_era_pin, 0);
    assert_eq!(registry.retire(1), PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT);

    // Ending loans allows checking replacement admission; mismatched desc fails closed.
    assert!(registry.end_borrow(1, true));
    assert!(registry.end_borrow(1, false));
    assert!(!registry.end_borrow(1, false));
    let bad_replace = registry.replace(1, boundary, image_b, desc_a);
    assert_eq!(
        bad_replace.status,
        PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED
    );

    // Mismatched requirement ID refuses replacement and keeps era 1 active.
    let image_c = b"PROVIDER-IMAGE-THREE";
    let desc_c = b"PROVIDER-DESC-THREE";
    registry.register_candidate(make_valid_candidate(boundary, image_c, desc_c, 999, 1, 666));
    let wrong_req = registry.replace(1, boundary, image_c, desc_c);
    assert_eq!(
        wrong_req.status,
        PROVIDER_CUSTODY_ERR_REPLACEMENT_NOT_ADMITTED
    );
    assert_eq!(registry.begin_borrow(1, false), PROVIDER_CUSTODY_OK);
    assert!(registry.end_borrow(1, false));

    // Quiescent valid replacement advances monotonic era pin and retires era 1.
    let ok_replace = registry.replace(1, boundary, image_b, desc_b);
    assert_eq!(ok_replace.status, PROVIDER_CUSTODY_OK);
    assert_eq!(ok_replace.new_era_pin, 2);
    assert_eq!(ok_replace.exported_machine_id, 555);
    assert_eq!(
        registry.begin_borrow(1, false),
        PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN
    );

    // Once-only retirement of era 2.
    assert_eq!(registry.retire(2), PROVIDER_CUSTODY_OK);
    assert_eq!(registry.retire(2), PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN);
}

fn plain_type_decl(
    id: u64,
    identity: TerminalIdentityIndex,
    multiplicity: StructuralMultiplicity,
    shape: StructuralTypeShape,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(0),
        requires: Vec::new(),
        quotient_carrier: None,
        id: StructuralTypeId::new(id).unwrap(),
        identity,
        owns_linear_claim: false,
        multiplicity,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    }
}

fn plain_field(
    id: u64,
    identity: TerminalIdentityIndex,
    field_type: StructuralFieldType,
) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex(0),
        inline_carrier: None,
        id: StructuralFieldId::new(id).unwrap(),
        identity,
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

fn build_load_provider_artifact(
    has_trap_crash_route: bool,
) -> (
    CanonicalTerminalArtifact,
    BoundaryMachineId,
    StructuralTypeId,
    StructuralTypeId,
    StructuralFieldId,
    StructuralFieldId,
    StructuralFieldId,
    StructuralFieldId,
) {
    let mut identities = TerminalIdentityTableBuilder::default();
    let loader_name = identities.intern("ProviderLoader::load_provider");
    let bytes_name = identities.intern("BytesView");
    let install_name = identities.intern("ProviderInstallation");
    let storage_name = identities.intern("ProviderStorage");
    let provider_name = identities.intern("Provider");
    let handle_name = identities.intern("handle");
    let ops_name = identities.intern("operations");
    let install_field_name = identities.intern("installation");
    let storage_field_name = identities.intern("storage");

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let bytes_type_id = StructuralTypeId::new(1).unwrap();
    let install_type_id = StructuralTypeId::new(2).unwrap();
    let storage_type_id = StructuralTypeId::new(3).unwrap();
    let provider_type_id = StructuralTypeId::new(4).unwrap();

    let handle_field_id = StructuralFieldId::new(1).unwrap();
    let ops_field_id = StructuralFieldId::new(2).unwrap();
    let install_field_id = StructuralFieldId::new(3).unwrap();
    let storage_field_id = StructuralFieldId::new(4).unwrap();

    let bytes_decl = plain_type_decl(
        1,
        bytes_name,
        StructuralMultiplicity::Unrestricted,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
    );
    let install_decl = plain_type_decl(
        2,
        install_name,
        StructuralMultiplicity::Unrestricted,
        StructuralTypeShape::Record {
            fields: vec![plain_field(
                1,
                handle_name,
                StructuralFieldType::Scalar(u64_ty),
            )],
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    );
    let storage_decl = plain_type_decl(
        3,
        storage_name,
        StructuralMultiplicity::Unrestricted,
        StructuralTypeShape::Record {
            fields: vec![
                plain_field(2, ops_name, StructuralFieldType::Scalar(u64_ty)),
                plain_field(
                    3,
                    install_field_name,
                    StructuralFieldType::Structural(install_type_id),
                ),
            ],
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    );
    let provider_decl = plain_type_decl(
        4,
        provider_name,
        StructuralMultiplicity::Affine,
        StructuralTypeShape::Record {
            fields: vec![plain_field(
                4,
                storage_field_name,
                StructuralFieldType::Structural(storage_type_id),
            )],
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    );

    let boundary_id = BoundaryMachineId::new(1).unwrap();
    let img_param_place = PlaceId::new(1).unwrap();
    let desc_param_place = PlaceId::new(2).unwrap();
    let result_place = PlaceId::new(3).unwrap();

    let crash_routes = if has_trap_crash_route {
        vec![CrashRouteBucket {
            cause: CrashCause::Trap,
            alternatives: vec![CrashRouteGuard::Truth],
        }]
    } else {
        Vec::new()
    };

    let boundary = BoundaryMachineDeclaration {
        id: boundary_id,
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: BoundaryRequirementKind::Machine,
        completion: BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        identity: loader_name,
        owner: NominalDeclarationIdentity::new(loader_name),
        attachment: None,
        parameter_order: vec![
            BoundaryParameterKind::Structural,
            BoundaryParameterKind::Structural,
        ],
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes,
        structural_parameters: vec![
            StructuralParameterDeclaration {
                place: img_param_place,
                position: 0,
                structural_type: bytes_type_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
            StructuralParameterDeclaration {
                place: desc_param_place,
                position: 1,
                structural_type: bytes_type_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
        ],
        result: BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type: provider_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }),
        result_lifetimes: None,
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_service_ceiling: Vec::new(),
        published_synchronous_entries: Vec::new(),
    };

    let entry_id = MachineId::new(1).unwrap();
    let call_op_id = OperationId::new(1).unwrap();
    let mut entry_block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnStructural {
            edge: EdgeId::new(1).unwrap(),
            source: result_place,
            returned_claims: Vec::new(),
            cleanup_actions: Vec::new().into(),
        },
    );
    entry_block.operations.push(Operation::unsuspended(
        call_op_id,
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: result_place,
            structural_type: provider_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        })),
        OperationKind::BoundaryCall {
            boundary: boundary_id,
            arguments: Vec::new().into(),
            structural_arguments: vec![
                StructuralArgument {
                    place: img_param_place,
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                },
                StructuralArgument {
                    place: desc_param_place,
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                },
            ]
            .into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
    ));

    let mut module = TerminalModule::for_entry(entry_id);
    module.identities = identities.build();
    module.layouts.native_layouts.insert(
        install_type_id,
        install_name,
        TerminalIdentityIndex::ABSENT,
        install_name,
        [terminal_psi::NativeLayoutFieldIdentity {
            field: handle_field_id,
            declaration_identity: handle_name,
        }],
        [],
    );
    module.layouts.native_layouts.insert(
        storage_type_id,
        storage_name,
        TerminalIdentityIndex::ABSENT,
        storage_name,
        [
            terminal_psi::NativeLayoutFieldIdentity {
                field: ops_field_id,
                declaration_identity: ops_name,
            },
            terminal_psi::NativeLayoutFieldIdentity {
                field: install_field_id,
                declaration_identity: install_field_name,
            },
        ],
        [],
    );
    module.layouts.native_layouts.insert(
        provider_type_id,
        provider_name,
        TerminalIdentityIndex::ABSENT,
        provider_name,
        [terminal_psi::NativeLayoutFieldIdentity {
            field: storage_field_id,
            declaration_identity: storage_field_name,
        }],
        [],
    );
    module
        .types
        .structural_types
        .extend([bytes_decl, install_decl, storage_decl, provider_decl]);
    module.interfaces.boundary_machines.push(boundary);
    module.machines.push(TerminalMachine {
        id: entry_id,
        entry: BlockId::new(1).unwrap(),
        blocks: vec![entry_block].into(),
        contract: MachineContract {
            parameter_order: vec![
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Structural,
            ],
            structural_parameters: vec![
                StructuralParameterDeclaration {
                    place: img_param_place,
                    position: 0,
                    structural_type: bytes_type_id,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
                StructuralParameterDeclaration {
                    place: desc_param_place,
                    position: 1,
                    structural_type: bytes_type_id,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
            ],
            result: TerminalMachineResult::Structural(StructuralResultDeclaration {
                place: PlaceId::new(4).unwrap(),
                structural_type: provider_type_id,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                reference_sources: Vec::new().into(),
            }),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        call_formations: Vec::new().into(),
        structural_places: vec![
            StructuralPlaceDeclaration {
                id: img_param_place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: desc_param_place,
                kind: StructuralPlaceKind::Parameter { position: 1 },
            },
            StructuralPlaceDeclaration {
                id: result_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: call_op_id,
                    structural_type: provider_type_id,
                },
            },
        ]
        .into(),
        block_entry_claims: Vec::new().into(),
        loan_completions: Vec::new().into(),
        content_identity_reshuffles: Vec::new().into(),
        content_partition_compositions: Vec::new().into(),
    });
    let optimization = build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    (
        artifact,
        boundary_id,
        bytes_type_id,
        provider_type_id,
        storage_field_id,
        ops_field_id,
        install_field_id,
        handle_field_id,
    )
}

fn run_instance_twin(
    has_trap_crash_route: bool,
    image_bytes: &[u8],
    desc_bytes: &[u8],
    candidate: OwnedProviderCandidate,
) -> (
    Result<TerminalExecutionStatus, terminal_interpreter::TerminalInstanceError>,
    ProviderLoaderRegistry,
    terminal_interpreter::TerminalInstance<'static, 'static>,
    StructuralFieldId,
    StructuralFieldId,
    StructuralFieldId,
    StructuralFieldId,
) {
    let (
        artifact,
        boundary_id,
        bytes_type_id,
        _provider_type_id,
        storage_field_id,
        ops_field_id,
        install_field_id,
        handle_field_id,
    ) = build_load_provider_artifact(has_trap_crash_route);
    let producer = psi_authorization::HostProducerTrust::accept("ba1-04 provider loader test");
    let authorized =
        psi_authorization::authorize_terminal_artifact(Arc::new(artifact), Some(&producer))
            .unwrap();
    let program = TerminalProgram::retain_authorized(&authorized);
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: None,
            host_imports: &[boundary_id],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .unwrap();

    let arguments = [
        TerminalStructuralValue {
            opaque_identity: 1,
            structural_type: bytes_type_id,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        },
        TerminalStructuralValue {
            opaque_identity: 2,
            structural_type: bytes_type_id,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        },
    ];
    let contents = [
        TerminalStructuralContents {
            argument_index: 0,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Bytes(Arc::from(image_bytes)),
            }],
        },
        TerminalStructuralContents {
            argument_index: 1,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Bytes(Arc::from(desc_bytes)),
            }],
        },
    ];
    let structural_inputs = TerminalStructuralInputs {
        arguments: &arguments,
        contents: &contents,
        ..TerminalStructuralInputs::default()
    };
    let mut instance = program
        .instantiate(TerminalInstantiation {
            float_evaluation: Default::default(),
            scalar_arguments: &[],
            structural_inputs,
            installation: Some(&supplies),
            account: None,
            entry_results: None,
            scalar_application: None,
            scalar_admission: None,
        })
        .unwrap();
    let registry = ProviderLoaderRegistry::new();
    registry.register_candidate(candidate);
    let boundary_decl = authorized
        .artifact()
        .semantic_module()
        .boundary_machine(boundary_id)
        .unwrap();
    let adapter = ProviderLoaderImport::new(
        boundary_decl,
        &authorized
            .artifact()
            .semantic_module()
            .types
            .structural_types,
        registry.clone(),
    )
    .unwrap();
    instance.bind_import(boundary_id, adapter).unwrap();
    let mut meter = terminal_work::WorkMeter::with_budget(10_000);
    let status = instance.invoke(&mut meter);
    (
        status,
        registry,
        instance,
        storage_field_id,
        ops_field_id,
        install_field_id,
        handle_field_id,
    )
}

#[test]
fn end_to_end_load_provider_positive_and_fail_closed_twins() {
    let boundary_id = BoundaryMachineId::new(1).unwrap();
    let img_a = b"PSITERM-PROVIDER-IMAGE-ALPHA-V1";
    let desc_a = b"COMPONENT-DESC-ALPHA-V1";
    let img_b = b"PSITERM-PROVIDER-IMAGE-BETA-V2!";
    let valid_a = make_valid_candidate(boundary_id, img_a, desc_a, 901, 1, 444);

    // Twin 1 (Positive): matching image + description + admitted policy returns Provider<R>.
    let (status, registry, instance, storage_f, ops_f, install_f, handle_f) =
        run_instance_twin(true, img_a, desc_a, valid_a);
    let TerminalExecutionStatus::Complete(TerminalExecutionResult::Structural(returned)) =
        status.unwrap()
    else {
        panic!("expected Complete(Structural) for valid provider load");
    };
    assert_eq!(registry.installed_count(), 1);
    assert_eq!(
        returned.value.structural_type,
        StructuralTypeId::new(4).unwrap()
    );
    let ops_val = instance
        .observe_storage(
            TerminalObservationRoot::Result,
            &[
                CanonicalStructuralPathSegment::Field(storage_f),
                CanonicalStructuralPathSegment::Field(ops_f),
            ],
        )
        .unwrap();
    let handle_val = instance
        .observe_storage(
            TerminalObservationRoot::Result,
            &[
                CanonicalStructuralPathSegment::Field(storage_f),
                CanonicalStructuralPathSegment::Field(install_f),
                CanonicalStructuralPathSegment::Field(handle_f),
            ],
        )
        .unwrap();
    assert!(matches!(
        ops_val,
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value: terminal_interpreter::TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(444),
                ..
            },
            ..
        })
    ));
    assert!(matches!(
        handle_val,
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value: terminal_interpreter::TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(1),
                ..
            },
            ..
        })
    ));

    // Twin 2 (Negative A): swapped description A paired with image B crashes with Trap.
    let (swap_status, swap_registry, ..) = run_instance_twin(true, img_b, desc_a, valid_a);
    assert!(matches!(
        swap_status,
        Ok(TerminalExecutionStatus::Crashed(ref crash)) if crash.cause == CrashCause::Trap
    ));
    assert_eq!(swap_registry.installed_count(), 0);

    // Twin 3 (Negative B): forged origin and dropped exclusion both crash with Trap.
    let mut forged = valid_a;
    forged.policy_input.construction_origin = PROVIDER_ORIGIN_STRUCT_LITERAL;
    let (forged_status, forged_registry, ..) = run_instance_twin(true, img_a, desc_a, forged);
    assert!(matches!(
        forged_status,
        Ok(TerminalExecutionStatus::Crashed(ref crash)) if crash.cause == CrashCause::Trap
    ));
    assert_eq!(forged_registry.installed_count(), 0);

    let mut dropped_excl = valid_a;
    dropped_excl.policy_input.exclusions_preserved = false;
    let (excl_status, excl_registry, ..) = run_instance_twin(true, img_a, desc_a, dropped_excl);
    assert!(matches!(
        excl_status,
        Ok(TerminalExecutionStatus::Crashed(ref crash)) if crash.cause == CrashCause::Trap
    ));
    assert_eq!(excl_registry.installed_count(), 0);

    // Twin 4 (Negative C): unmet runtime obligation or zero exported machine crashes with Trap.
    let mut unmet_import = valid_a;
    unmet_import.import_count = 1;
    let mut unmet_obligation = valid_a;
    unmet_obligation.obligation_count = 1;
    let mut unmet_custody = valid_a;
    unmet_custody.custody_count = 1;
    let mut unmet_outgoing = valid_a;
    unmet_outgoing.outgoing_count = 1;
    let mut zero_machine = valid_a;
    zero_machine.exported_machine_id = 0;
    for bad in [
        unmet_import,
        unmet_obligation,
        unmet_custody,
        unmet_outgoing,
        zero_machine,
    ] {
        let (bad_status, bad_registry, ..) = run_instance_twin(true, img_a, desc_a, bad);
        assert!(matches!(
            bad_status,
            Ok(TerminalExecutionStatus::Crashed(ref crash)) if crash.cause == CrashCause::Trap
        ));
        assert_eq!(bad_registry.installed_count(), 0);
    }

    // Twin 5 (Negative D): boundary without declared `crashes? Trap` fails closed.
    let (undeclared_status, undeclared_registry, ..) =
        run_instance_twin(false, img_b, desc_a, valid_a);
    assert!(undeclared_status.is_err());
    assert_eq!(undeclared_registry.installed_count(), 0);

    // Twin 6 (Negative E): contained execution refuses ProviderLoaderImport before dispatch.
    let (artifact, boundary_id, bytes_type_id, ..) = build_load_provider_artifact(true);
    let received = Arc::new(CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap());
    let contained = psi_authorization::admit_contained_interpretation(received).unwrap();
    let program = TerminalProgram::admit_contained(&contained);
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: None,
            host_imports: &[boundary_id],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .unwrap();
    let sponsor = build_model::accounting::BuildEvaluationSponsor::new_with_measurement(
        build_model::contracts::BuildEvaluationSponsorLimits::new(
            1_000_000, 1, 1, 1, 100_000, 1_000_000, 100_000, 1_000_000,
        )
        .unwrap(),
        build_model::contracts::EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: build_model::contracts::TerminalStorageScheduleIdentity::CURRENT,
        },
    )
    .unwrap();
    let account = sponsor
        .begin_invocation(sponsor.measurement(), 1_000_000)
        .unwrap();
    let arguments = [
        TerminalStructuralValue {
            opaque_identity: 1,
            structural_type: bytes_type_id,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        },
        TerminalStructuralValue {
            opaque_identity: 2,
            structural_type: bytes_type_id,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        },
    ];
    let contents = [
        TerminalStructuralContents {
            argument_index: 0,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Bytes(Arc::from(img_a.as_slice())),
            }],
        },
        TerminalStructuralContents {
            argument_index: 1,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Bytes(Arc::from(desc_a.as_slice())),
            }],
        },
    ];
    let mut contained_instance = program
        .instantiate(TerminalInstantiation {
            float_evaluation: Default::default(),
            scalar_arguments: &[],
            structural_inputs: TerminalStructuralInputs {
                arguments: &arguments,
                contents: &contents,
                ..TerminalStructuralInputs::default()
            },
            installation: Some(&supplies),
            account: Some(&account),
            entry_results: None,
            scalar_application: None,
            scalar_admission: None,
        })
        .unwrap();
    let contained_registry = ProviderLoaderRegistry::new();
    contained_registry.register_candidate(valid_a);
    let boundary_decl = contained
        .artifact()
        .semantic_module()
        .boundary_machine(boundary_id)
        .unwrap();
    let adapter = ProviderLoaderImport::new(
        boundary_decl,
        &contained
            .artifact()
            .semantic_module()
            .types
            .structural_types,
        contained_registry,
    )
    .unwrap();
    assert!(
        contained_instance
            .bind_import(boundary_id, adapter)
            .is_err()
    );
}

#[test]
fn provider_loader_registry_enforces_code_placement_wx_and_quarantines_incomplete_drain() {
    use crate::executable_installation::HostExecutableInstallationError;
    use access_admission::{CodePlacementPhase, RetirementCompletionFacts, WriteXorExecuteMode};

    let boundary = BoundaryMachineId::new(71).unwrap();
    let image_a = b"PROVIDER-EXEC-IMAGE-A";
    let desc_a = b"PROVIDER-EXEC-DESC-A";
    let image_b = b"PROVIDER-EXEC-IMAGE-B";
    let desc_b = b"PROVIDER-EXEC-DESC-B";

    let registry = ProviderLoaderRegistry::new();
    let mut convention_cand = make_valid_candidate(boundary, image_a, desc_a, 910, 1, 701);
    convention_cand.policy_input.request.wx_mode = WX_CONVENTION_ONLY;
    registry.register_candidate(convention_cand);
    registry.register_candidate(make_valid_candidate(boundary, image_b, desc_b, 910, 1, 702));

    let slot_a = registry.load_provider(boundary, image_a, desc_a).unwrap();
    assert!(matches!(
        registry.placement_phase(slot_a.era_pin),
        Some(CodePlacementPhase::Installed {
            wx_mode: WriteXorExecuteMode::ConventionOnly,
            ..
        })
    ));
    assert_eq!(registry.retire(slot_a.era_pin), PROVIDER_CUSTODY_OK);
    assert_eq!(
        registry.placement_phase(slot_a.era_pin),
        Some(CodePlacementPhase::Writable)
    );

    let slot_b = registry.load_provider(boundary, image_b, desc_b).unwrap();
    assert_eq!(
        registry.begin_borrow(slot_b.era_pin, false),
        PROVIDER_CUSTODY_OK
    );
    let err = registry
        .retire_placement_with_facts(
            slot_b.era_pin,
            RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            },
        )
        .expect_err("live borrow pin must quarantine placement on retirement");
    assert_eq!(
        err,
        HostExecutableInstallationError::QuarantinedOnIncompleteDrain
    );
    assert!(matches!(
        registry.placement_phase(slot_b.era_pin),
        Some(CodePlacementPhase::Quarantined { .. })
    ));
    assert_eq!(
        registry.begin_borrow(slot_b.era_pin, false),
        PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT
    );
    assert_eq!(
        registry.retire(slot_b.era_pin),
        PROVIDER_CUSTODY_ERR_ERA_NOT_QUIESCENT
    );
}
