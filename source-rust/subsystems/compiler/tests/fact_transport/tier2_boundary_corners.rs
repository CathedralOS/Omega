//! Tier 2 (`tier2_*`): Boundary and corner cases across mixed signed/unsigned,
//! IEEE f64 raw identity vs equality, `RuntimeIndex` prefix invalidation vs
//! disjoint siblings, shared mutable alias invalidation, `StructuralCase`,
//! acyclic joins vs ranked loops, `DataDomain`, `May` vs `Must` crash modality,
//! `PSIOEXE\0` empty-optimization literal identity, and `ValueRange`/`ValueOrder`
//! arithmetic corners.
// Support test module for `fact_transport`: exercises Tier 2 edge cases in
// signedness, float identity, aliasing, joins/loops, load limits, and `PSIOEXE\0`.

use crate::harness::{
    compile_fixture_expect_rejected, compile_fixture_to_psi, saved_scalar_route_psi_bytes,
};
use operation_evidence::value_ranges::{ValueOrder, ValueRange};
use optimization::PsiOptimizationSelections;
use optimization_unit::{AcceptedObligationFact, AcceptedObligationOwner};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, OperationId, ScalarType,
};
use terminal_codec::{
    CanonicalTerminalArtifact, CanonicalTerminalArtifactError, CodecError, PsiLoadLimits,
    PsiOptimizationExecutionRecord, PsiOptimizationExecutionRecordDecodeError,
    PsiOptimizationExecutionRecordError, build_identity_optimization_execution_record,
    decode_psi_optimization_execution_record, encode_psi_optimization_execution_record,
};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

// ---------------------------------------------------------------------------
// 1. Mixed signed / unsigned boundaries (2 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_signed_to_unsigned_with_non_negative_guard_compiles() {
    compile_fixture_to_psi("tier2/signed_to_unsigned_ok.omg")
        .expect("signed i64 >= 0 as u64 must compile");
}

#[test]
fn tier2_signed_to_unsigned_without_guard_is_rejected() {
    compile_fixture_expect_rejected("tier2/signed_to_unsigned_bad.omg");
}

// ---------------------------------------------------------------------------
// 2. IEEE f64 raw identity vs equality corners (3 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_float_identity_reflexive_and_copy_compile() {
    compile_fixture_to_psi("tier2/float_identity_ok.omg")
        .expect("reflexive and copy raw f64 Identity must compile");
}

#[test]
fn tier2_float_signed_zeros_identity_is_rejected() {
    compile_fixture_expect_rejected("tier2/float_signed_zeros_bad.omg");
}

#[test]
fn tier2_float_equality_does_not_imply_raw_identity() {
    compile_fixture_expect_rejected("tier2/float_eq_to_identity_bad.omg");
}

// ---------------------------------------------------------------------------
// 3. RuntimeIndex prefix invalidation vs disjoint sibling & slices (4 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_runtime_index_store_preserves_disjoint_sibling_field() {
    compile_fixture_to_psi("tier2/runtime_index_preserve_sibling_ok.omg")
        .expect("runtime array store must preserve disjoint sibling field");
}

#[test]
fn tier2_runtime_index_store_invalidates_fixed_element() {
    compile_fixture_expect_rejected("tier2/runtime_index_invalidate_fixed_bad.omg");
}

#[test]
fn tier2_slice_bounds_with_length_guard_compiles() {
    compile_fixture_to_psi("tier2/slice_bounds_ok.omg")
        .expect("slice access guarded by index < view.length must compile");
}

#[test]
fn tier2_slice_bounds_without_length_guard_is_rejected() {
    compile_fixture_expect_rejected("tier2/slice_bounds_bad.omg");
}

// ---------------------------------------------------------------------------
// 4. Shared mutable alias, StructuralCase, Joins, Ranked Loops, Domains, Modality (9 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_shared_mutable_alias_invalidates_prior_storage_fact() {
    compile_fixture_expect_rejected("tier2/shared_mutable_alias_bad.omg");
}

#[test]
fn tier2_structural_case_with_membership_premise_compiles() {
    compile_fixture_to_psi("tier2/structural_case_ok.omg")
        .expect("StructuralCase guarded by mode in Mode::Busy must compile");
}

#[test]
fn tier2_structural_case_unproved_postcondition_is_rejected() {
    compile_fixture_expect_rejected("tier2/structural_case_bad.omg");
}

#[test]
fn tier2_branch_guard_inside_arm_compiles() {
    compile_fixture_to_psi("tier2/branch_join_ok.omg")
        .expect("arm-local guard must justify subtraction inside true arm");
}

#[test]
fn tier2_branch_guard_widened_past_acyclic_join_is_rejected() {
    compile_fixture_expect_rejected("tier2/branch_join_bad.omg");
}

#[test]
fn tier2_ranked_recursive_loop_compiles() {
    compile_fixture_to_psi("tier2/ranked_loop_ok.omg")
        .expect("ranked decreasing loop must compile");
}

#[test]
fn tier2_non_decreasing_cyclic_cut_is_rejected() {
    compile_fixture_expect_rejected("tier2/ranked_loop_bad.omg");
}

#[test]
fn tier2_data_domain_valid_write_compiles() {
    compile_fixture_to_psi("tier2/data_domain_ok.omg")
        .expect("DataDomain write satisfying requires must compile");
}

#[test]
fn tier2_data_domain_unguarded_write_is_rejected() {
    compile_fixture_expect_rejected("tier2/data_domain_bad.omg");
}

#[test]
fn tier2_undeclared_may_crash_modality_is_rejected() {
    compile_fixture_expect_rejected("tier2/may_crash_undeclared_bad.omg");
}

// ---------------------------------------------------------------------------
// 5. PSIOEXE\0 empty-optimization literal identity (Firewall A) (2 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_psioexe_empty_optimization_identity_roundtrips() {
    let artifact = CanonicalTerminalArtifact::from_bytes(saved_scalar_route_psi_bytes())
        .expect("decode saved artifact");
    let record = build_identity_optimization_execution_record(artifact.semantic_module())
        .expect("build identity PSIOEXE record");
    assert!(record.selections().is_empty());
    assert_eq!(record.input_semantic(), record.output_semantic());

    let encoded = encode_psi_optimization_execution_record(&record);
    assert_eq!(&encoded[..8], b"PSIOEXE\0");
    let decoded = decode_psi_optimization_execution_record(&encoded)
        .expect("identity PSIOEXE record must decode cleanly");
    assert_eq!(decoded, record);
    decoded
        .validate_output(artifact.view().identity())
        .expect("identity PSIOEXE must match semantic identity");
}

#[test]
fn tier2_psioexe_empty_optimization_rejects_input_not_equal_output() {
    let artifact = CanonicalTerminalArtifact::from_bytes(saved_scalar_route_psi_bytes())
        .expect("decode saved artifact");
    let input_identity = artifact.view().identity();
    let altered_output = TerminalPsiIdentity {
        vocabulary_marker: input_identity.vocabulary_marker,
        program_fingerprint: SemanticFingerprint::from_bytes([0xEE; 32]),
    };

    // Direct API refusal:
    let api_error = PsiOptimizationExecutionRecord::new(
        PsiOptimizationSelections::default(),
        input_identity,
        altered_output,
    )
    .expect_err("empty selections with input != output must be rejected");
    assert_eq!(
        api_error,
        PsiOptimizationExecutionRecordError::IdentityStageChangedProduct
    );

    // Raw-wire tamper refusal: flip last byte of output_semantic in valid identity PSIOEXE\0.
    let valid_record = build_identity_optimization_execution_record(artifact.semantic_module())
        .expect("build valid identity record");
    let mut forged_bytes = encode_psi_optimization_execution_record(&valid_record);
    let last_byte = forged_bytes.last_mut().expect("non-empty PSIOEXE bytes");
    *last_byte ^= 0x01;
    let decode_error = decode_psi_optimization_execution_record(&forged_bytes)
        .expect_err("forged PSIOEXE bytes with empty selection and changed output must fail");
    assert!(
        matches!(
            decode_error,
            PsiOptimizationExecutionRecordDecodeError::InvalidRecord(
                PsiOptimizationExecutionRecordError::IdentityStageChangedProduct
            )
        ),
        "expected IdentityStageChangedProduct, got: {decode_error:?}"
    );
}

// ---------------------------------------------------------------------------
// 6. ValueRange & ValueOrder boundary arithmetic corners (3 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_value_range_carrier_extremes_u64_max_and_i64_min() {
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let u64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(u64_type)).unwrap();
    let i64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(i64_type)).unwrap();

    assert_eq!(u64_carrier.min, 0);
    assert_eq!(u64_carrier.max, i128::from(u64::MAX));
    assert!(u64_carrier.is_non_negative());

    assert_eq!(i64_carrier.min, i128::from(i64::MIN));
    assert_eq!(i64_carrier.max, i128::from(i64::MAX));
    assert!(!i64_carrier.is_non_negative());

    // Exact vs wrapping addition at u64::MAX boundary must diverge!
    let near_max = ValueRange::new(i128::from(u64::MAX) - 1, i128::from(u64::MAX)).unwrap();
    let add_two = ValueRange::new(2, 2).unwrap();
    let exact_sum = near_max.add_exact(add_two, u64_carrier);
    let wrapping_sum = near_max.add_wrapping(add_two, u64_carrier);
    assert!(
        exact_sum.is_none(),
        "add_exact overflowing u64::MAX must yield None (empty/impossible exact result)"
    );
    assert_eq!(
        wrapping_sum, u64_carrier,
        "add_wrapping crossing u64::MAX soundly widens to the full u64 carrier"
    );
    assert_eq!(
        ValueRange::new(0, 60)
            .unwrap()
            .add_wrapping(add_two, u64_carrier),
        ValueRange::new(2, 62).unwrap(),
        "non-wrapping add_wrapping stays tight"
    );
}

#[test]
fn tier2_value_range_sub_exact_vs_sub_wrapping_and_join_lattice() {
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(u64_type)).unwrap();

    let small = ValueRange::new(0, 5).unwrap();
    let subtract_ten = ValueRange::new(10, 10).unwrap();
    assert!(
        small.sub_exact(subtract_ten, u64_carrier).is_none(),
        "sub_exact underflowing u64 must yield None"
    );
    let wrapped = small.sub_wrapping(subtract_ten, u64_carrier);
    assert_eq!(
        wrapped, u64_carrier,
        "sub_wrapping underflowing u64 soundly widens to the full u64 carrier"
    );
    assert_eq!(
        ValueRange::new(20, 30)
            .unwrap()
            .sub_wrapping(subtract_ten, u64_carrier),
        ValueRange::new(10, 20).unwrap(),
        "non-wrapping sub_wrapping stays tight"
    );

    // Join lattice: union covers both arms; intersect rejects disjoint arms.
    let left_arm = ValueRange::new(0, 10).unwrap();
    let right_arm = ValueRange::new(20, 30).unwrap();
    assert_eq!(left_arm.union(right_arm), ValueRange::new(0, 30).unwrap());
    assert!(left_arm.intersect(right_arm).is_none());
}

#[test]
fn tier2_value_order_contradictory_empty_mask_never_decides() {
    let empty_order = ValueOrder::LESS.intersect(ValueOrder::EQUAL);
    assert_eq!(empty_order.decides(ValueOrder::LESS), None);
    assert_eq!(empty_order.decides(ValueOrder::EQUAL), None);
    assert_eq!(empty_order.decides(ValueOrder::LESS_OR_EQUAL), None);
    assert_eq!(
        ValueOrder::LESS.decides(ValueOrder::LESS_OR_EQUAL),
        Some(true)
    );
    assert_eq!(ValueOrder::LESS.decides(ValueOrder::EQUAL), Some(false));
    assert_eq!(ValueOrder::LESS_OR_EQUAL.decides(ValueOrder::LESS), None);
}

// ---------------------------------------------------------------------------
// 7. PsiLoadLimits & AcceptedObligationOwner separation corners (2 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier2_psi_load_limits_enforces_input_bytes_and_work_budget() {
    let raw_bytes = saved_scalar_route_psi_bytes();

    // Tight byte ceiling must fail closed with InputTooLarge resource refusal:
    let expected_limit = (raw_bytes.len() - 1) as u64;
    let tight_bytes = PsiLoadLimits {
        max_input_bytes: Some(expected_limit),
        ..PsiLoadLimits::default()
    };
    let size_error = CanonicalTerminalArtifact::from_bytes_within(raw_bytes, tight_bytes)
        .expect_err("PsiLoadLimits with max_input_bytes < artifact length must refuse");
    assert!(
        size_error.is_resource_refusal(),
        "expected resource refusal for max_input_bytes, got: {size_error:?}"
    );
    assert!(
        matches!(
            size_error,
            CanonicalTerminalArtifactError::Semantic(CodecError::InputTooLarge { limit, actual })
                if limit == expected_limit && actual == raw_bytes.len() as u64
        ),
        "expected InputTooLarge({expected_limit}, {}), got: {size_error:?}",
        raw_bytes.len()
    );

    // Exhausted work budget must fail closed with LoadWorkExhausted resource refusal:
    let tight_work = PsiLoadLimits {
        max_input_bytes: Some(raw_bytes.len() as u64),
        work_units: 1,
    };
    let work_error = CanonicalTerminalArtifact::from_bytes_within(raw_bytes, tight_work)
        .expect_err("PsiLoadLimits with insufficient work_units must refuse");
    assert!(
        work_error.is_resource_refusal(),
        "expected resource refusal for work_units, got: {work_error:?}"
    );
    assert!(
        matches!(
            work_error,
            CanonicalTerminalArtifactError::Semantic(CodecError::LoadWorkExhausted {
                limit: 1,
                ..
            })
        ),
        "expected LoadWorkExhausted(limit=1), got: {work_error:?}"
    );

    // Exact byte limit with default work budget must succeed:
    let exact_limits = PsiLoadLimits {
        max_input_bytes: Some(raw_bytes.len() as u64),
        ..PsiLoadLimits::default()
    };
    assert!(
        CanonicalTerminalArtifact::from_bytes_within(raw_bytes, exact_limits).is_ok(),
        "PsiLoadLimits matching artifact size and default work budget must succeed"
    );
}

#[test]
fn tier2_accepted_obligation_owner_variants_have_distinct_identities() {
    let psi_identity = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([0x7A; 32]),
    };
    let bundle_digest = [0x8B; 32];
    let machine_id = MachineId::new(1).unwrap();
    let obligation_id = ObligationId::new(1).unwrap();
    let proposition = b"index < length".to_vec();

    let operation_fact = AcceptedObligationFact::new(
        psi_identity,
        bundle_digest,
        machine_id,
        AcceptedObligationOwner::Operation(OperationId::new(1).unwrap()),
        obligation_id,
        proposition.clone(),
    );
    let edge_fact = AcceptedObligationFact::new(
        psi_identity,
        bundle_digest,
        machine_id,
        AcceptedObligationOwner::Edge(EdgeId::new(1).unwrap()),
        obligation_id,
        proposition.clone(),
    );
    let terminator_fact = AcceptedObligationFact::new(
        psi_identity,
        bundle_digest,
        machine_id,
        AcceptedObligationOwner::Terminator(BlockId::new(1).unwrap()),
        obligation_id,
        proposition,
    );

    assert!(operation_fact.has_canonical_identity());
    assert!(edge_fact.has_canonical_identity());
    assert!(terminator_fact.has_canonical_identity());
    assert_ne!(operation_fact.identity, edge_fact.identity);
    assert_ne!(operation_fact.identity, terminator_fact.identity);
    assert_ne!(edge_fact.identity, terminator_fact.identity);
}
