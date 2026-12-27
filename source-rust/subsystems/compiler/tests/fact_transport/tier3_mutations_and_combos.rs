//! Tier 3 (`mut_1_*`..`mut_6_*`, `tier3_*`): Full 6-category mutation suite and
//! pairwise cross-boundary end-to-end pipeline verification.
// Support test module for `fact_transport`: injects `MUT-1`..`MUT-6` faults
// (dropped seals, substitutions, stale facts, scope widening, tamper) and audits live bodies.

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use crate::harness::run_native_executable;
use crate::harness::{
    FactTransportReportRow, compile_fixture_expect_rejected, compile_fixture_to_psi,
    compile_project_to_psi_and_native, duplicate_first_seal_in_psioevd,
    emit_retained_native_body_for_audit, fixture_rejected_at_checking_stage, fixtures_root,
    flip_bit_in_psioevd, machine_has_name, run_psi_artifact, saved_scalar_route_psi_bytes,
    strip_psioevd_section, transplant_psioevd, truncate_psioevd,
};
use abstract_operations::{AbstractOperationPlan, StructuralTypeCatalog};
use compiler::stage_validators::{StageValidationResult, StageValidator, StageValidatorRequest};
use compiler::{CompileOptions, CompileRequest, NativeTarget, Program, TargetProviderInstallation};
use operation_evidence::value_ranges::{MachineValueRanges, ProvedValueRanges, ValueRange};
use optimization::PsiOptimizationSelections;
use optimization_core::{AcceptedObligationFactIdentity, OptimizationSelections};
use optimization_unit::{
    AcceptedObligationFact, AcceptedObligationFactIndexError, AcceptedObligationOwner,
    attach_accepted_obligation_facts, reconstruct_psi_optimization_unit_seed,
};
use psi_authorization::{
    ArtifactTrustError, HostProducerTrust, admit_contained_interpretation,
    authorize_terminal_artifact,
};
use published_object_verification::fact_transport::{
    ExactArithmeticKind, ExactOperationTokenRecord, audit_exact_token_records,
    audit_proved_value_ranges_snapshot, sealed_index_order_record,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, OperationId, ScalarType,
    ValueId,
};
use std::sync::Arc;
use target::TargetProfile;
use terminal_codec::{
    CanonicalTerminalArtifact, CanonicalTerminalArtifactEnvelopeError,
    CanonicalTerminalArtifactError, CodecError, EvidenceSealValidationError, EvidenceSealValidator,
    PsiOptimizationExecutionRecord, PsiOptimizationExecutionRecordError,
};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

fn minimal_optimization_unit(
    psi_identity: TerminalPsiIdentity,
) -> optimization_unit::PsiOptimizationUnit {
    let entry_machine = MachineId::new(1).unwrap();
    let abstract_plan = AbstractOperationPlan {
        psi: psi_identity,
        entry: entry_machine,
        structural_types: StructuralTypeCatalog::default(),
        boundary_machines: Vec::new(),
        provider_candidates: Vec::new(),
        callables: Default::default(),
        identities: Default::default(),
        functions: Vec::new(),
        proved_value_ranges: ProvedValueRanges::empty(),
    };
    reconstruct_psi_optimization_unit_seed(
        &abstract_plan,
        terminal_work::WorkSchedule::CURRENT.identity(),
    )
    .expect("construct empty optimization unit seed")
}

// ---------------------------------------------------------------------------
// MUT-1: Dropped facts, obligations, seals, and retained originals (5 tests)
// ---------------------------------------------------------------------------

#[test]
fn mut_1_strip_psioevd_changes_manifest_identity_and_drops_seals() {
    let original_bytes = saved_scalar_route_psi_bytes();
    let original = Arc::new(CanonicalTerminalArtifact::from_bytes(original_bytes).unwrap());
    let original_seals = original
        .published_evidence()
        .expect("saved artifact must have seals")
        .seals
        .len();
    assert!(original_seals > 0);

    let trust = HostProducerTrust::accept("mut1 strip psioevd test");
    let authorized = authorize_terminal_artifact(Arc::clone(&original), Some(&trust)).unwrap();

    let stripped_bytes = strip_psioevd_section(original_bytes);
    let stripped = CanonicalTerminalArtifact::from_bytes(&stripped_bytes)
        .expect("stripped artifact remains structurally decodable as seal-less v4");
    assert!(
        stripped.published_evidence().is_none(),
        "stripped artifact must have zero published seals"
    );
    assert_ne!(
        stripped.manifest().identity(),
        original.manifest().identity(),
        "stripping PSIOEVD must change the publication manifest identity"
    );

    let mismatch = authorized
        .require_artifact(&stripped)
        .expect_err("prior authorization must refuse artifact whose PSIOEVD section was stripped");
    assert!(
        matches!(mismatch, ArtifactTrustError::ArtifactMismatch { .. }),
        "expected ArtifactMismatch, got: {mismatch:?}"
    );
}

#[test]
fn mut_1_drop_proved_value_ranges_entry_detected_by_published_objects() {
    let published = compile_fixture_to_psi("tier1/relational_ranges.omg").unwrap();
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .unwrap();
    let upstream = ProvedValueRanges::from_machines(module.machines.iter());
    let dropped_downstream = ProvedValueRanges::empty();

    let report = audit_proved_value_ranges_snapshot(
        module,
        &[machine.id],
        &upstream,
        &upstream,
        &dropped_downstream,
    );
    assert!(!report.is_clean(false));
    assert!(
        report.unexplained_loss_count() >= 4,
        "dropping MachineValueRanges + parameter_order must record UnexplainedLoss: {report:?}"
    );
}

#[test]
fn mut_1_drop_sealed_index_order_detected_by_published_objects() {
    let published = compile_fixture_to_psi("tier1/relational_ranges.omg").unwrap();
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .unwrap();

    let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
    upstream.set_sealed_index_orders(vec![sealed_index_order_record(
        machine.id,
        OperationId::new(1).unwrap(),
        ObligationId::new(1).unwrap(),
        [0x5A; 32],
        machine.parameters[0].id,
        machine.parameters[1].id,
    )]);
    let downstream_without_seals = ProvedValueRanges::from_machines(module.machines.iter());

    let report = audit_proved_value_ranges_snapshot(
        module,
        &[machine.id],
        &upstream,
        &upstream,
        &downstream_without_seals,
    );
    assert!(!report.is_clean(false));
    assert_eq!(report.sealed_index_orders_lost, 1);
    assert_eq!(report.unexplained_loss_count(), 1);
}

#[test]
fn mut_1_missing_retained_stage_inputs_fails_closed_replay_unavailable() {
    // Emit a real native artifact through native_compiler with empty validators so
    // originals are NOT retained, then pass empty RetainedStageInputs directly to
    // published_object_verification::verify_retained_fact_transport -> must refuse!
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let trust = HostProducerTrust::accept("mut1 replay unavailable");
    let authorized = authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap();
    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();
    let emission = native_compiler::prepare_saved_program(
        authorized,
        native_compiler::SavedProgramTarget {
            profile,
            installation: TargetProviderInstallation::new(
                artifact.manifest().identity(),
                profile,
                Default::default(),
            ),
            requested_boundaries: Vec::new(),
            application: Default::default(),
            optimizations: &optimization_settings,
            behavior_exclusions: &[],
            x86_features: target::X86FeatureSet::EMPTY,
            x86_scalar_fma_provider: None,
        },
    )
    .expect("prepare saved program")
    .emit(&[], &StageValidatorRequest::default())
    .expect("emit native image without validators");

    let native_artifact::RequestedNativeArtifact::Direct(object_artifact) =
        emission.image.parts().0
    else {
        panic!("expected Direct object artifact for linux_x86_64");
    };
    let empty_archive = published_object_verification::RetainedStageInputs::default();
    let error = published_object_verification::verify_retained_fact_transport(
        object_artifact.object(),
        &empty_archive,
        false,
    )
    .expect_err("audit without retained originals must fail closed");
    assert!(
        error.message.contains("ReplayUnavailable"),
        "expected ReplayUnavailable diagnostic, got: {}",
        error.message
    );
}

#[test]
fn mut_1_drop_source_premise_refused_by_stage06() {
    compile_fixture_expect_rejected("tier1/call_contract_bad.omg");
    compile_fixture_expect_rejected("tier2/slice_bounds_bad.omg");
}

// ---------------------------------------------------------------------------
// MUT-2: Incorrect / silent / same-cost substitutions (6 tests)
// ---------------------------------------------------------------------------

#[test]
fn mut_2_tamper_accepted_obligation_fact_fields_invalidates_canonical_identity() {
    let psi_identity = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([0x12; 32]),
    };
    let base = AcceptedObligationFact::new(
        psi_identity,
        [0x34; 32],
        MachineId::new(1).unwrap(),
        AcceptedObligationOwner::Operation(OperationId::new(7).unwrap()),
        ObligationId::new(3).unwrap(),
        b"index < length".to_vec(),
    );
    assert!(base.has_canonical_identity());

    let mut tampered_proposition = base.clone();
    tampered_proposition.proposition = b"index <= length".to_vec();
    assert!(!tampered_proposition.has_canonical_identity());

    let mut tampered_owner_edge = base.clone();
    tampered_owner_edge.owner = AcceptedObligationOwner::Edge(EdgeId::new(7).unwrap());
    assert!(!tampered_owner_edge.has_canonical_identity());

    let mut tampered_owner_terminator = base.clone();
    tampered_owner_terminator.owner = AcceptedObligationOwner::Terminator(BlockId::new(7).unwrap());
    assert!(!tampered_owner_terminator.has_canonical_identity());

    let mut tampered_machine = base.clone();
    tampered_machine.machine = MachineId::new(2).unwrap();
    assert!(!tampered_machine.has_canonical_identity());

    let mut tampered_obligation = base.clone();
    tampered_obligation.obligation = ObligationId::new(9).unwrap();
    assert!(!tampered_obligation.has_canonical_identity());
}

#[test]
fn mut_2_attach_accepted_obligation_facts_rejects_invalid_duplicate_and_foreign() {
    let psi_identity = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([0x44; 32]),
    };
    let foreign_psi = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([0x55; 32]),
    };
    let valid_fact = AcceptedObligationFact::new(
        psi_identity,
        [0x66; 32],
        MachineId::new(1).unwrap(),
        AcceptedObligationOwner::Operation(OperationId::new(1).unwrap()),
        ObligationId::new(1).unwrap(),
        b"exact-add".to_vec(),
    );

    // 1. Tampered identity -> InvalidFactIdentity
    let mut tampered = valid_fact.clone();
    tampered.proposition.push(0xFF);
    let invalid_identity_error =
        attach_accepted_obligation_facts(minimal_optimization_unit(psi_identity), vec![tampered])
            .expect_err("tampered fact must be rejected");
    assert_eq!(
        invalid_identity_error,
        AcceptedObligationFactIndexError::InvalidFactIdentity
    );

    // 2. Duplicate owner/obligation -> DuplicateOwner
    let duplicate_owner_error = attach_accepted_obligation_facts(
        minimal_optimization_unit(psi_identity),
        vec![valid_fact.clone(), valid_fact.clone()],
    )
    .expect_err("duplicate owner fact must be rejected");
    assert_eq!(
        duplicate_owner_error,
        AcceptedObligationFactIndexError::DuplicateOwner
    );

    // 3. Foreign TerminalPsiIdentity -> TerminalIdentityMismatch
    let foreign_fact = AcceptedObligationFact::new(
        foreign_psi,
        [0x66; 32],
        MachineId::new(1).unwrap(),
        AcceptedObligationOwner::Operation(OperationId::new(1).unwrap()),
        ObligationId::new(1).unwrap(),
        b"exact-add".to_vec(),
    );
    let foreign_identity_error = attach_accepted_obligation_facts(
        minimal_optimization_unit(psi_identity),
        vec![foreign_fact],
    )
    .expect_err("foreign psi identity must be rejected");
    assert_eq!(
        foreign_identity_error,
        AcceptedObligationFactIndexError::TerminalIdentityMismatch
    );

    // 4. Valid attachment succeeds, and double-attachment fails with AlreadyAttached
    let attached = attach_accepted_obligation_facts(
        minimal_optimization_unit(psi_identity),
        vec![valid_fact.clone()],
    )
    .expect("valid fact attachment must succeed");
    let already_attached_error = attach_accepted_obligation_facts(attached, vec![valid_fact])
        .expect_err("attaching facts twice must be rejected");
    assert_eq!(
        already_attached_error,
        AcceptedObligationFactIndexError::AlreadyAttached
    );
}

#[test]
fn mut_2_same_cost_constants_14762_native_and_psi_parity() {
    let manifest = fixtures_root().join("tier3/same_cost_constants/build.omg");
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let bundle = compile_project_to_psi_and_native(&manifest, Some(&all_validators), false);
    assert!(
        bundle
            .validations
            .iter()
            .all(|row| row.result == StageValidationResult::Passed)
    );

    let (psi_exit, psi_stdout, _) =
        run_psi_artifact(&bundle.psi, false).expect("Psi execution of #14762 fixture");
    assert_eq!(
        psi_exit, 0,
        "#14762 fixture must compute 0 + 1 + 1 == 2 in Psi"
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let (native_exit, native_stdout, _) = run_native_executable(&bundle.native_bytes);
        assert_eq!(
            native_exit, psi_exit,
            "#14762 native vs Psi exit mismatch (possible same-cost constant conflation)"
        );
        assert_eq!(native_stdout, psi_stdout);
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let _ = psi_stdout;
}

#[test]
fn mut_2_duplicate_exact_defs_14987_native_psi_parity_and_exact_token_gate() {
    let manifest = fixtures_root().join("tier3/duplicate_exact_defs/build.omg");
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let bundle = compile_project_to_psi_and_native(&manifest, Some(&all_validators), false);
    assert!(
        bundle
            .validations
            .iter()
            .all(|row| row.result == StageValidationResult::Passed)
    );

    let (psi_exit, psi_stdout, _) =
        run_psi_artifact(&bundle.psi, false).expect("Psi execution of #14987 fixture");
    assert_eq!(psi_exit, 0, "#14987 fixture must compute 5023 in Psi");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let (native_exit, native_stdout, _) = run_native_executable(&bundle.native_bytes);
        assert_eq!(native_exit, psi_exit);
        assert_eq!(native_stdout, psi_stdout);
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let _ = psi_stdout;

    // Verify independent exact-token mutation gate for #14987 (duplicate add + x - 1023):
    let machine_id = MachineId::new(1).unwrap();
    let first_add = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0x11; 32]),
        left_value: Some(ValueId::new(1).unwrap()),
        right_value: Some(ValueId::new(2).unwrap()),
    };
    let second_add = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(2).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0x22; 32]),
        left_value: Some(ValueId::new(1).unwrap()),
        right_value: Some(ValueId::new(2).unwrap()),
    };
    let exact_subtract_1023 = ExactOperationTokenRecord {
        machine: machine_id,
        operator: ExactArithmeticKind::Subtract,
        obligation: ObligationId::new(3).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0x33; 32]),
        left_value: Some(ValueId::new(3).unwrap()),
        right_value: None,
    };

    // Collapsing second_add and rewriting exact_subtract_1023 -> wrapping add leaves 2 absent tokens:
    let absent_default = audit_exact_token_records(
        &[first_add, second_add, exact_subtract_1023],
        &[first_add],
        false,
    );
    assert_eq!(absent_default.exact_tokens_in, 3);
    assert_eq!(absent_default.exact_tokens_retained, 1);
    assert_eq!(absent_default.exact_tokens_absent, 2);

    let absent_strict = audit_exact_token_records(
        &[first_add, second_add, exact_subtract_1023],
        &[first_add],
        true,
    );
    assert!(!absent_strict.is_clean(true));
    assert_eq!(absent_strict.unexplained_loss_count(), 2);

    // Transplanting exact_subtract_1023's digest onto an ExactAdd MUST ALWAYS fail as SilentSubstitution!
    let transplanted = ExactOperationTokenRecord {
        operator: ExactArithmeticKind::Add,
        ..exact_subtract_1023
    };
    let substitution_report =
        audit_exact_token_records(&[exact_subtract_1023], &[transplanted], false);
    assert!(!substitution_report.is_clean(false));
    assert_eq!(substitution_report.silent_substitution_count(), 1);
}

#[test]
fn mut_2_exact_vs_wrapping_sub_divergence_not_substitutable() {
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let carrier = ValueRange::from_scalar_type(ScalarType::Integer(u64_type)).unwrap();
    let left = ValueRange::new(0, 100).unwrap();
    let right = ValueRange::new(1023, 1023).unwrap();
    assert!(
        left.sub_exact(right, carrier).is_none(),
        "exact subtraction underflowing u64 is impossible (None)"
    );
    let wrapped = left.sub_wrapping(right, carrier);
    assert_eq!(
        wrapped, carrier,
        "wrapping subtraction underflowing u64 remains total and widens to full carrier"
    );
}

#[test]
fn mut_2_swapped_non_commutative_exact_subtract_rejected_as_substitution() {
    let subtract_token = ExactOperationTokenRecord {
        machine: MachineId::new(1).unwrap(),
        operator: ExactArithmeticKind::Subtract,
        obligation: ObligationId::new(5).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0x77; 32]),
        left_value: Some(ValueId::new(10).unwrap()),
        right_value: Some(ValueId::new(20).unwrap()),
    };
    let swapped = ExactOperationTokenRecord {
        left_value: Some(ValueId::new(20).unwrap()),
        right_value: Some(ValueId::new(10).unwrap()),
        ..subtract_token
    };
    let report = audit_exact_token_records(&[subtract_token], &[swapped], false);
    assert!(!report.is_clean(false));
    assert_eq!(report.silent_substitution_count(), 1);
}

// ---------------------------------------------------------------------------
// MUT-3: Stale facts after write, mutating call, or broken window (4 tests)
// ---------------------------------------------------------------------------

#[test]
fn mut_3_post_write_stale_claim_rejected() {
    compile_fixture_expect_rejected("tier1/field_stale_bad.omg");
}

#[test]
fn mut_3_post_mutating_call_clobber_stale_claim_rejected() {
    compile_fixture_expect_rejected("tier1/mutating_call_bad.omg");
}

#[test]
fn mut_3_broken_restore_window_rejected() {
    compile_fixture_expect_rejected("tier1/restore_window_bad.omg");
}

#[test]
fn mut_3_mutating_write_and_call_native_psi_execution_reflects_mutation() {
    let manifest = fixtures_root().join("tier3/mutating_fields_and_calls/build.omg");
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let bundle = compile_project_to_psi_and_native(&manifest, Some(&all_validators), false);
    assert!(
        bundle
            .validations
            .iter()
            .all(|row| row.result == StageValidationResult::Passed)
    );

    let (psi_exit, psi_stdout, _) =
        run_psi_artifact(&bundle.psi, false).expect("Psi execution of mutating_fields_and_calls");
    assert_eq!(
        psi_exit, 0,
        "Psi must observe updated field & call values (153)"
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let (native_exit, native_stdout, _) = run_native_executable(&bundle.native_bytes);
        assert_eq!(
            native_exit, psi_exit,
            "native execution diverged from Psi on mutating write/call (possible stale constant fold)"
        );
        assert_eq!(native_stdout, psi_stdout);
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let _ = psi_stdout;
}

// ---------------------------------------------------------------------------
// MUT-4: Invalid scope widening & May->Must modality widening (5 tests)
// ---------------------------------------------------------------------------

#[test]
fn mut_4_branch_arm_to_join_widening_rejected() {
    compile_fixture_expect_rejected("tier2/branch_join_bad.omg");
}

#[test]
fn mut_4_non_decreasing_loop_cut_rejected() {
    compile_fixture_expect_rejected("tier2/ranked_loop_bad.omg");
}

#[test]
fn mut_4_proved_value_ranges_entry_widening_rejected_by_published_objects() {
    let published = compile_fixture_to_psi("tier1/relational_ranges.omg").unwrap();
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .unwrap();
    let upstream = ProvedValueRanges::from_machines(module.machines.iter());

    let widened_entry = MachineValueRanges {
        parameters: vec![
            (machine.parameters[0].id, ValueRange::new(0, 500).unwrap()),
            (machine.parameters[1].id, ValueRange::new(0, 500).unwrap()),
        ],
        return_range: Some(ValueRange::new(0, 500).unwrap()),
    };
    let widened = ProvedValueRanges::from_entries(vec![(machine.id, widened_entry)]);

    let report =
        audit_proved_value_ranges_snapshot(module, &[machine.id], &upstream, &upstream, &widened);
    assert!(!report.is_clean(false));
    assert_eq!(report.entry_ranges_widened, 3);
    assert_eq!(report.invalid_scope_widening_count(), 3);
}

#[test]
fn mut_4_join_union_vs_intersect_soundness() {
    let branch_a = ValueRange::new(1, 10).unwrap();
    let branch_b = ValueRange::new(5, 20).unwrap();
    let joined = branch_a.union(branch_b);
    let unsound_narrowed = branch_a.intersect(branch_b).unwrap();
    // Sound join must include all values from both branches; intersection drops [1..4] and [11..20].
    assert_eq!(joined, ValueRange::new(1, 20).unwrap());
    assert!(unsound_narrowed.min > branch_a.min && unsound_narrowed.max < branch_b.max);
}

#[test]
fn mut_4_may_to_must_crash_widening_rejected() {
    compile_fixture_expect_rejected("tier2/may_crash_undeclared_bad.omg");
}

// ---------------------------------------------------------------------------
// MUT-5: Incorrect field / prefix invalidation in BOTH directions (4 tests)
// ---------------------------------------------------------------------------

#[test]
fn mut_5_direction_a_runtime_index_under_invalidation_rejected() {
    compile_fixture_expect_rejected("tier2/runtime_index_invalidate_fixed_bad.omg");
}

#[test]
fn mut_5_direction_a_overlapping_field_under_invalidation_rejected() {
    compile_fixture_expect_rejected("tier1/field_stale_bad.omg");
}

#[test]
fn mut_5_direction_b_disjoint_sibling_field_and_snapshot_preserved() {
    compile_fixture_to_psi("tier2/runtime_index_preserve_sibling_ok.omg")
        .expect("runtime array store must NOT over-invalidate disjoint table.tag");
    compile_fixture_to_psi("tier1/field_preserve_ok.omg")
        .expect("pair.first write must NOT over-invalidate disjoint pair.second");
    compile_fixture_to_psi("tier1/snapshot_survives_ok.omg")
        .expect("boxed.value write must NOT over-invalidate captured SSA snapshot");
}

#[test]
fn mut_5_shared_mutable_alias_invalidates_prior_fact() {
    compile_fixture_expect_rejected("tier2/shared_mutable_alias_bad.omg");
}

// ---------------------------------------------------------------------------
// MUT-6: Lost obligations, tampered PSIOEVD\0 seals & trust boundary (7 tests)
// ---------------------------------------------------------------------------

#[test]
fn mut_6_bitflip_in_psioevd_seal_fingerprint_and_payload_rejected() {
    let raw_bytes = saved_scalar_route_psi_bytes();

    // Flip last byte inside the packed PSIOEVD format-2 section; must fail closed.
    let flipped_fingerprint = flip_bit_in_psioevd(raw_bytes, 0);
    let fingerprint_error = CanonicalTerminalArtifact::from_bytes(&flipped_fingerprint)
        .expect_err("bit-flip in PSIOEVD section must be rejected");
    assert!(
        matches!(
            fingerprint_error,
            CanonicalTerminalArtifactError::Semantic(
                CodecError::NonCanonicalEncoding
                    | CodecError::UnexpectedEnd
                    | CodecError::MalformedMathematicalProofEvidence(
                        "operation evidence seal fingerprint mismatch"
                    )
            )
        ),
        "expected packed decode or seal fingerprint rejection, got: {fingerprint_error:?}"
    );

    // Flipping a bit inside a decoded seal's SHA-256 fingerprint must be rejected
    // with the exact seal fingerprint mismatch diagnostic.
    let intact = CanonicalTerminalArtifact::from_bytes(raw_bytes).expect("decode intact artifact");
    let evidence = intact
        .published_evidence()
        .expect("saved artifact must carry PSIOEVD seals");
    let mut tampered_seals = evidence.seals.clone();
    let tampered = tampered_seals
        .make_mut()
        .last_mut()
        .expect("non-empty seals");
    let expected_machine = tampered.machine;
    let expected_obligation = tampered.obligation;
    tampered.fingerprint[31] ^= 0x01;
    assert!(
        matches!(
            EvidenceSealValidator::validate_all_seals(
                intact.semantic_module(),
                &tampered_seals,
                false,
            ),
            Err(EvidenceSealValidationError::SealMismatch {
                machine,
                obligation,
                ..
            }) if machine == expected_machine && obligation == expected_obligation
        ),
        "tampered seal fingerprint must be rejected with SealMismatch for the exact seal"
    );

    // Flip a byte earlier in the PSIOEVD payload (offset 40 before end, inside proof/goal bytes)
    let flipped_payload = flip_bit_in_psioevd(raw_bytes, 40);
    let payload_error = CanonicalTerminalArtifact::from_bytes(&flipped_payload)
        .expect_err("bit-flip inside PSIOEVD payload must be rejected");
    assert!(
        matches!(
            payload_error,
            CanonicalTerminalArtifactError::Semantic(ref codec_error)
                if !codec_error.is_resource_refusal()
        ),
        "expected non-resource Semantic codec rejection on payload bit-flip, got: {payload_error:?}"
    );
}

#[test]
fn mut_6_truncate_psioevd_rejected() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let truncated = truncate_psioevd(raw_bytes, 16);
    let truncated_error = CanonicalTerminalArtifact::from_bytes(&truncated)
        .expect_err("truncated PSIOEVD companion section must be rejected");
    assert_eq!(
        truncated_error,
        CanonicalTerminalArtifactError::Semantic(CodecError::UnexpectedEnd),
        "expected Semantic(UnexpectedEnd) on truncated PSIOEVD, got: {truncated_error:?}"
    );

    // Also test raw publication tail truncation without adjusting publication_len
    let parsed = crate::harness::parse_psiart_v4(raw_bytes);
    let raw_truncated = &raw_bytes[..parsed.publication_range.end - 10];
    let raw_truncated_error = CanonicalTerminalArtifact::from_bytes(raw_truncated)
        .expect_err("truncated PSIART v4 publication tail must be rejected");
    assert_eq!(
        raw_truncated_error,
        CanonicalTerminalArtifactError::Envelope(
            CanonicalTerminalArtifactEnvelopeError::UnexpectedEnd
        ),
        "expected Envelope(UnexpectedEnd) on raw publication tail truncation, got: {raw_truncated_error:?}"
    );
    // When a Section 6 PSIALN proof ledger is appended, truncating its tail must also fail closed.
    if parsed.publication_range.end < raw_bytes.len() {
        let ledger_truncated = &raw_bytes[..raw_bytes.len() - 10];
        let ledger_truncated_error = CanonicalTerminalArtifact::from_bytes(ledger_truncated)
            .expect_err("truncated PSIART v4 Section 6 proof ledger must be rejected");
        assert_eq!(
            ledger_truncated_error,
            CanonicalTerminalArtifactError::Envelope(
                CanonicalTerminalArtifactEnvelopeError::NonCanonicalSections
            ),
            "expected Envelope(NonCanonicalSections) on truncated Section 6 ledger, got: {ledger_truncated_error:?}"
        );
    }
}

#[test]
fn mut_6_duplicate_seal_in_psioevd_rejected() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let duplicated = duplicate_first_seal_in_psioevd(raw_bytes);
    let error = CanonicalTerminalArtifact::from_bytes(&duplicated)
        .expect_err("duplicate seal in PSIOEVD must be rejected");
    assert!(
        matches!(
            error,
            CanonicalTerminalArtifactError::Publication(ref message)
                if message.contains("DuplicateSeal")
        ),
        "expected Publication(DuplicateSeal) error, got: {error:?}"
    );
}

#[test]
fn mut_6_transplant_psioevd_across_modules_raw_and_patched_fp_rejected() {
    let donor_bytes = saved_scalar_route_psi_bytes();
    let target_manifest = fixtures_root().join("tier3/same_cost_constants/build.omg");
    let target_bundle = compile_project_to_psi_and_native(&target_manifest, None, false);
    assert!(
        target_bundle.seal_count > 0,
        "target artifact must have seals to verify transplant"
    );

    // 1. Raw cross-module transplant (foreign program_fingerprint + donor seals)
    let raw_transplanted = transplant_psioevd(&target_bundle.psi_bytes, donor_bytes, false);
    let raw_error = CanonicalTerminalArtifact::from_bytes(&raw_transplanted)
        .expect_err("raw PSIOEVD transplant across modules must be rejected");
    assert!(
        matches!(
            raw_error,
            CanonicalTerminalArtifactError::Publication(ref message)
                if message.contains("UnownedSeal") || message.contains("SealMismatch")
        ) || matches!(
            raw_error,
            CanonicalTerminalArtifactError::Envelope(
                CanonicalTerminalArtifactEnvelopeError::InvalidPublication
            )
        ),
        "expected Publication(UnownedSeal/SealMismatch) or InvalidPublication, got: {raw_error:?}"
    );

    // 2. Patched-fingerprint transplant (header matches target module, but seals belong to donor)
    let patched_transplanted = transplant_psioevd(&target_bundle.psi_bytes, donor_bytes, true);
    let patched_error = CanonicalTerminalArtifact::from_bytes(&patched_transplanted).expect_err(
        "patched-fingerprint PSIOEVD transplant must still be rejected by seal validation",
    );
    assert!(
        matches!(
            patched_error,
            CanonicalTerminalArtifactError::Publication(ref message)
                if message.contains("UnownedSeal") || message.contains("SealMismatch")
        ),
        "expected Publication(UnownedSeal/SealMismatch) on patched transplant, got: {patched_error:?}"
    );
}

#[test]
fn mut_6_tamper_dormant_unselected_machine_seal_rejected_by_project_for_machines() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap();
    let evidence = artifact
        .published_evidence()
        .expect("saved artifact must carry seals");
    assert!(!evidence.seals.is_empty());

    // Pick a seal and corrupt its fingerprint while projecting only for another machine (or entry).
    let mut damaged = evidence.as_ref().clone();
    let damaged_machine = damaged.seals[0].machine;
    damaged.seals[0].fingerprint[0] ^= 0x80;

    let selected_machine = artifact
        .semantic_module()
        .machines
        .iter()
        .find(|machine| machine.id != damaged_machine)
        .map(|machine| machine.id)
        .unwrap_or(damaged_machine);

    let error = damaged
        .project_for_machines(artifact.semantic_module(), &[selected_machine])
        .expect_err("project_for_machines must validate and reject damaged dormant seals");
    assert!(
        matches!(
            error,
            EvidenceSealValidationError::SealMismatch { .. }
                | EvidenceSealValidationError::Codec(_)
        ),
        "expected seal mismatch/codec error on damaged dormant seal, got: {error:?}"
    );
}

#[test]
fn mut_6_contained_psi_refused_by_native_and_authorize_none_refused() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());

    assert!(matches!(
        authorize_terminal_artifact(Arc::clone(&artifact), None),
        Err(ArtifactTrustError::ProducerTrustRequired)
    ));

    let contained = admit_contained_interpretation(Arc::clone(&artifact)).unwrap();
    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();
    let refusal = compiler::compile(
        CompileRequest::Native {
            program: Program::ContainedPsi {
                program: contained,
                target: NativeTarget {
                    profile,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        profile,
                        Default::default(),
                    ),
                    requested_boundaries: Vec::new(),
                    application: Default::default(),
                    optimizations: &optimization_settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        CompileOptions::default(),
    )
    .err()
    .expect("native compilation must refuse ContainedPsi");
    assert!(format!("{refusal:?}").contains("producer trust"));
}

#[test]
fn mut_6_forged_empty_psioexe_with_changed_output_rejected() {
    let artifact = CanonicalTerminalArtifact::from_bytes(saved_scalar_route_psi_bytes()).unwrap();
    let input = artifact.view().identity();
    let forged_output = TerminalPsiIdentity {
        vocabulary_marker: input.vocabulary_marker,
        program_fingerprint: SemanticFingerprint::from_bytes([0xCC; 32]),
    };
    let error = PsiOptimizationExecutionRecord::new(
        PsiOptimizationSelections::default(),
        input,
        forged_output,
    )
    .expect_err("empty optimization selection claiming changed output must fail");
    assert_eq!(
        error,
        PsiOptimizationExecutionRecordError::IdentityStageChangedProduct
    );
}

// ---------------------------------------------------------------------------
// Tier 3 Pairwise Cross-Boundary End-to-End Combinations (2 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier3_combo_cross_boundary_pipeline_validated_and_parity_checked() {
    let manifest = fixtures_root().join("tier3/combined_boundaries/build.omg");
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let bundle = compile_project_to_psi_and_native(&manifest, Some(&all_validators), true);

    assert_eq!(bundle.validations.len(), StageValidator::ROSTER.len());
    assert!(
        bundle
            .validations
            .iter()
            .all(|row| row.result == StageValidationResult::Passed)
    );
    assert!(
        bundle.seal_count > 0,
        "combined_boundaries must publish PSIOEVD seals"
    );

    // Run LIVE independent published-objects fact-transport verification on real populated
    // RetainedStageInputs (Stage 00 -> Stage 02 -> Stage 04 -> Stage 06), NOT self-comparison.
    let retained_body = emit_retained_native_body_for_audit(
        Arc::clone(&bundle.psi),
        TargetProfile::LinuxX64,
        &OptimizationSelections::default(),
    );
    published_object_verification::verify_retained_target_operations(
        retained_body.published.object(),
        &retained_body.archive,
    )
    .expect("live retained target-operation correspondence must pass on combined_boundaries");
    published_object_verification::verify_retained_fixed_frame(
        retained_body.published.object(),
        &retained_body.archive,
    )
    .expect("live retained fixed-frame correspondence must pass on combined_boundaries");

    let live_report = published_object_verification::verify_retained_fact_transport(
        retained_body.published.object(),
        &retained_body.archive,
        true,
    )
    .expect("live retained fact-transport audit must succeed on combined_boundaries");
    assert!(
        live_report.denominators_conserved(),
        "live fact-transport denominators not conserved: {live_report:?}"
    );
    assert!(
        live_report.machines_checked > 0,
        "live fact-transport audit must inspect lowered machines"
    );
    assert_eq!(live_report.unexplained_loss_count(), 0);
    assert_eq!(live_report.silent_substitution_count(), 0);

    let (psi_exit, psi_stdout, _) =
        run_psi_artifact(&bundle.psi, false).expect("Psi execution of combined_boundaries");
    assert_eq!(psi_exit, 0, "combined_boundaries must compute 107 in Psi");

    let (contained_exit, contained_stdout, _) = run_psi_artifact(&bundle.psi, true)
        .expect("contained Psi execution of combined_boundaries");
    assert_eq!(contained_exit, psi_exit);
    assert_eq!(contained_stdout, psi_stdout);

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let (native_exit, native_stdout, _) = run_native_executable(&bundle.native_bytes);
        assert_eq!(native_exit, psi_exit);
        assert_eq!(native_stdout, psi_stdout);
    }

    println!(
        "{}",
        live_report.format_report_line("rust", "end_to_end_combo", "combined_boundaries")
    );
    assert!(
        live_report.is_clean(true),
        "incomplete accounting on combined_boundaries: {live_report:?}"
    );
}

#[test]
fn tier3_live_retained_stage_inputs_audit_and_mismatched_archive_rejected() {
    let duplicate_defs_manifest = fixtures_root().join("tier3/duplicate_exact_defs/build.omg");
    let same_cost_manifest = fixtures_root().join("tier3/same_cost_constants/build.omg");
    let (duplicate_defs_psi, _) =
        crate::harness::compile_project_to_psi_only(&duplicate_defs_manifest);
    let (same_cost_psi, _) = crate::harness::compile_project_to_psi_only(&same_cost_manifest);

    let duplicate_body = emit_retained_native_body_for_audit(
        duplicate_defs_psi,
        TargetProfile::LinuxX64,
        &OptimizationSelections::default(),
    );
    let same_cost_body = emit_retained_native_body_for_audit(
        same_cost_psi,
        TargetProfile::LinuxX64,
        &OptimizationSelections::default(),
    );

    for (name, body) in [
        ("duplicate_exact_defs", &duplicate_body),
        ("same_cost_constants", &same_cost_body),
    ] {
        published_object_verification::verify_retained_target_operations(
            body.published.object(),
            &body.archive,
        )
        .unwrap_or_else(|error| panic!("target-op correspondence failed on `{name}`: {error:?}"));
        published_object_verification::verify_retained_fixed_frame(
            body.published.object(),
            &body.archive,
        )
        .unwrap_or_else(|error| panic!("fixed-frame correspondence failed on `{name}`: {error:?}"));

        let report = published_object_verification::verify_retained_fact_transport(
            body.published.object(),
            &body.archive,
            true,
        )
        .unwrap_or_else(|error| panic!("live fact-transport audit failed on `{name}`: {error:?}"));
        assert!(
            report.denominators_conserved(),
            "denominators not conserved on `{name}`: {report:?}"
        );
        assert!(
            report.machines_checked > 0,
            "expected lowered machines audited on `{name}`"
        );
        assert_eq!(report.unexplained_loss_count(), 0);
        assert_eq!(report.silent_substitution_count(), 0);
    }

    // Mismatched RetainedStageInputs from another object MUST fail closed!
    let mismatch_error = published_object_verification::verify_retained_fact_transport(
        duplicate_body.published.object(),
        &same_cost_body.archive,
        false,
    )
    .expect_err("passing RetainedStageInputs from another body must fail closed");
    assert!(
        mismatch_error.message.contains("belongs to another object")
            || mismatch_error.message.contains("another"),
        "expected mismatched-object refusal, got: {}",
        mismatch_error.message
    );
}

#[test]
fn tier3_combo_mut_summary_report_emits_zero_undetected_mutations() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let original = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let trust = HostProducerTrust::accept("tier3 live mutation matrix");
    let authorized = authorize_terminal_artifact(Arc::clone(&original), Some(&trust)).unwrap();

    // Live probe for each of MUT-1..MUT-6 (zero hardcoded counts):
    let mut detected_categories = 0usize;

    // MUT-1: Stripped PSIOEVD must be rejected by prior authorization with ArtifactMismatch.
    let stripped =
        CanonicalTerminalArtifact::from_bytes(&strip_psioevd_section(raw_bytes)).unwrap();
    if matches!(
        authorized.require_artifact(&stripped),
        Err(ArtifactTrustError::ArtifactMismatch { .. })
    ) {
        detected_categories += 1;
    }

    // MUT-2: Swapped non-commutative ExactSubtract token must be rejected as SilentSubstitution.
    let subtract_token = ExactOperationTokenRecord {
        machine: MachineId::new(1).unwrap(),
        operator: ExactArithmeticKind::Subtract,
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([0x55; 32]),
        left_value: Some(ValueId::new(1).unwrap()),
        right_value: Some(ValueId::new(2).unwrap()),
    };
    let swapped_subtract = ExactOperationTokenRecord {
        left_value: Some(ValueId::new(2).unwrap()),
        right_value: Some(ValueId::new(1).unwrap()),
        ..subtract_token
    };
    if audit_exact_token_records(&[subtract_token], &[swapped_subtract], false)
        .silent_substitution_count()
        > 0
    {
        detected_categories += 1;
    }

    // MUT-3: Stale post-write fact must be refused specifically by Stage 06 Checking.
    if fixture_rejected_at_checking_stage("tier1/field_stale_bad.omg") {
        detected_categories += 1;
    }

    // MUT-4: Branch-arm guard widened across acyclic join must be refused by Stage 06 Checking.
    if fixture_rejected_at_checking_stage("tier2/branch_join_bad.omg") {
        detected_categories += 1;
    }

    // MUT-5: Runtime-index store under-invalidation refused at Stage 06 AND disjoint sibling preserved.
    if fixture_rejected_at_checking_stage("tier2/runtime_index_invalidate_fixed_bad.omg")
        && compile_fixture_to_psi("tier2/runtime_index_preserve_sibling_ok.omg").is_ok()
    {
        detected_categories += 1;
    }

    // MUT-6: Both a raw wire bit-flip in packed PSIOEVD format 2 and a direct
    // seal fingerprint bit-flip must be refused fail-closed.
    let raw_bitflip_rejected = matches!(
        CanonicalTerminalArtifact::from_bytes(&flip_bit_in_psioevd(raw_bytes, 0)),
        Err(CanonicalTerminalArtifactError::Semantic(
            CodecError::NonCanonicalEncoding
                | CodecError::UnexpectedEnd
                | CodecError::MalformedMathematicalProofEvidence(
                    "operation evidence seal fingerprint mismatch"
                )
        ))
    );
    let seal_fingerprint_rejected = CanonicalTerminalArtifact::from_bytes(raw_bytes)
        .ok()
        .is_some_and(|intact| {
            intact.published_evidence().is_some_and(|evidence| {
                let mut tampered_seals = evidence.seals.clone();
                let Some(last) = tampered_seals.make_mut().last_mut() else {
                    return false;
                };
                let expected_machine = last.machine;
                let expected_obligation = last.obligation;
                last.fingerprint[31] ^= 0x01;
                matches!(
                    EvidenceSealValidator::validate_all_seals(
                        intact.semantic_module(),
                        &tampered_seals,
                        false,
                    ),
                    Err(EvidenceSealValidationError::SealMismatch {
                        machine,
                        obligation,
                        ..
                    }) if machine == expected_machine && obligation == expected_obligation
                )
            })
        });
    if raw_bitflip_rejected && seal_fingerprint_rejected {
        detected_categories += 1;
    }

    let undetected = 6usize.saturating_sub(detected_categories);
    let row = FactTransportReportRow {
        implementation: "rust",
        boundary: "mutation_suite_mut1_to_mut6",
        workload: "six_category_mutation_matrix".to_string(),
        supported: detected_categories,
        unsupported: 0,
        unresolved: undetected,
        inapplicable: 0,
        facts_in: 6,
        preserved: detected_categories,
        ..Default::default()
    };
    let rendered = row.format_line();
    assert!(rendered.starts_with("[fact-transport-report]"));
    assert_eq!(
        detected_categories, 6,
        "all 6 mutation categories (MUT-1..MUT-6) must be independently detected"
    );
    assert!(rendered.contains("unexplained_loss=0"));
    assert!(rendered.contains("silent_substitution=0"));
    row.emit();
}
