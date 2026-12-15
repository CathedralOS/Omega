/*
We test ordinary and interrupt boundary entry validation, state-footprint
evidence firewalling, fragment canonicalization before identity hashing, policy
rejection vs. invalid accepted plan diagnostics, and the pinned byte-stream
encoding of `StatePlan`.
*/

use super::{call_signature, integer_signature, strict_x86_entry};
use crate::plans::{
    BoundaryPlanDiagnostic, BoundaryPlanResult, CallingPolicy, CallingPolicyRejection, EntryStack,
    MachineRegime, MachineRegister, MachineState, MachineStateSet, Preemption, RegisterSet,
    StateFootprintEvidence, StatePlan, SystemVEightbyteClass, ValueShape,
    encode_state_plan_identity, evaluate_ordinary_boundary_entry_plan,
    validate_boundary_entry_plan, validate_boundary_plan_result,
};

#[test]
fn ordinary_firmware_entry_has_no_interrupted_state_obligation() {
    let signature = integer_signature(2);
    let validated = evaluate_ordinary_boundary_entry_plan(CallingPolicy::MicrosoftX64, &signature)
        .expect("ordinary Microsoft x64 boundary entry");
    let plan = validated.plan();

    assert_eq!(plan.state.initial_regime, MachineRegime::X86Long64);
    assert!(plan.state.interrupted_state.is_empty());
    assert!(plan.state.saved_state.is_empty());
    assert!(plan.state.restored_state.is_empty());
    assert_eq!(plan.state.stack, EntryStack::ProviderSelected);
    assert_eq!(plan.state.preemption, Preemption::NotApplicable);
    assert!(
        plan.state
            .permitted_transitive_use
            .contains_all(MachineStateSet::new([MachineState::GeneralRegisters]))
    );
    assert!(
        plan.state
            .permitted_transitive_use
            .contains_all(MachineStateSet::new([MachineState::VectorRegisters]))
    );
    assert!(
        plan.state
            .permitted_transitive_use
            .contains_all(MachineStateSet::new([MachineState::Flags]))
    );
}

#[test]
fn boundary_entry_validation_rejects_unsaved_permitted_state() {
    let mut plan = strict_x86_entry();
    validate_boundary_entry_plan(plan.clone(), &integer_signature(1))
        .expect("strict plan is coherent");
    plan.state.permitted_transitive_use = plan
        .state
        .permitted_transitive_use
        .union(MachineStateSet::new([MachineState::VectorRegisters]));
    let error =
        validate_boundary_entry_plan(plan, &integer_signature(1)).expect_err("SIMD is not saved");
    assert!(error.0.contains("does not save"));
}

#[test]
fn emitted_evidence_is_firewalled_from_contract_identity() {
    let plan = strict_x86_entry();
    let validated = validate_boundary_entry_plan(plan, &integer_signature(1)).expect("entry plan");
    let identity = validated.contract_report_fingerprint();
    let evidence_a = StateFootprintEvidence::new(
        RegisterSet::new([MachineRegister::X86Rax]),
        MachineStateSet::new([MachineState::GeneralRegisters]),
    );
    let evidence_b = StateFootprintEvidence::new(
        RegisterSet::new([MachineRegister::X86Rax, MachineRegister::X86Rcx]),
        MachineStateSet::new([MachineState::GeneralRegisters, MachineState::Flags]),
    );
    assert_ne!(
        evidence_a.evidence_report_fingerprint(),
        evidence_b.evidence_report_fingerprint()
    );
    assert_eq!(identity, validated.contract_report_fingerprint());
}

#[test]
fn evaluated_state_plan_changes_contract_identity() {
    let first = strict_x86_entry();
    let mut second = first.clone();
    second.state.stack = EntryStack::Dedicated { class: 2 };
    let first =
        validate_boundary_entry_plan(first, &integer_signature(1)).expect("first entry plan");
    let second =
        validate_boundary_entry_plan(second, &integer_signature(1)).expect("second entry plan");
    assert_ne!(
        first.contract_report_fingerprint(),
        second.contract_report_fingerprint()
    );
}

#[test]
fn accepted_policy_results_canonicalize_fragment_order_before_identity() {
    let shape = ValueShape::system_v_aggregate(
        16,
        8,
        SystemVEightbyteClass::Integer,
        SystemVEightbyteClass::Sse,
    );
    let signature = call_signature(vec![shape], None);
    let baseline = evaluate_ordinary_boundary_entry_plan(CallingPolicy::SystemVAMD64, &signature)
        .expect("ordinary mixed-aggregate entry");
    let mut authored = baseline.plan().clone();
    authored.call.parameters[0].locations.reverse();

    let accepted =
        validate_boundary_plan_result(BoundaryPlanResult::Accepted(authored), &signature)
            .expect("semantically equivalent authored plan");

    assert_eq!(
        accepted.plan().call.parameters[0].locations,
        baseline.plan().call.parameters[0].locations
    );
    assert_eq!(
        accepted.contract_report_fingerprint(),
        baseline.contract_report_fingerprint()
    );
}

#[test]
fn plan_identity_derives_from_normalized_contract_not_abi_tag() {
    let signature = integer_signature(2);
    let baseline = evaluate_ordinary_boundary_entry_plan(CallingPolicy::Aapcs64, &signature)
        .expect("ordinary AAPCS64 entry");
    let mut retagged = baseline.plan().clone();
    retagged.call.policy = CallingPolicy::DarwinAapcs64;
    let retagged =
        validate_boundary_entry_plan(retagged, &signature).expect("identical normalized contract");

    assert_eq!(
        baseline.contract_report_fingerprint(),
        retagged.contract_report_fingerprint()
    );
    assert_eq!(
        baseline.contract_commitment_digest(),
        retagged.contract_commitment_digest()
    );

    let mut shifted = baseline.plan().clone();
    shifted.call.shadow_bytes = 32;
    let shifted =
        validate_boundary_entry_plan(shifted, &signature).expect("distinct normalized contract");
    assert_ne!(
        baseline.contract_report_fingerprint(),
        shifted.contract_report_fingerprint()
    );
    assert_ne!(
        baseline.contract_commitment_digest(),
        shifted.contract_commitment_digest()
    );
}

#[test]
fn rejected_policy_results_cannot_acquire_contract_identity() {
    let result = validate_boundary_plan_result(
        BoundaryPlanResult::Rejected(CallingPolicyRejection::new(
            "interrupt policies do not admit return values",
        )),
        &integer_signature(1),
    );

    let BoundaryPlanDiagnostic::Rejected(rejection) =
        result.expect_err("policy rejection must not validate")
    else {
        panic!("policy rejection was reported as a malformed accepted plan");
    };
    assert_eq!(
        rejection.reason(),
        "interrupt policies do not admit return values"
    );
}

#[test]
fn invalid_accepted_policy_plan_is_distinct_from_policy_rejection() {
    let mut plan = strict_x86_entry();
    plan.call.stack_alignment = 3;
    let result =
        validate_boundary_plan_result(BoundaryPlanResult::Accepted(plan), &integer_signature(1));

    let BoundaryPlanDiagnostic::InvalidAcceptedPlan(diagnostic) =
        result.expect_err("invalid accepted plan must fail validation")
    else {
        panic!("invalid accepted plan was reported as policy rejection");
    };
    assert!(diagnostic.0.contains("stack alignment"));
}

#[test]
fn call_clobbers_must_fit_the_entry_state_ceiling() {
    let mut plan = strict_x86_entry();
    plan.call.ordinary_clobbers = RegisterSet::new(
        plan.call
            .ordinary_clobbers
            .as_slice()
            .iter()
            .copied()
            .chain([MachineRegister::X86Xmm(0)]),
    );
    let error = validate_boundary_entry_plan(plan, &integer_signature(1))
        .expect_err("unsaved SIMD clobber must reject");
    assert!(error.0.contains("clobbers exceed"));
}

fn pinned_state_plan(
    initial_regime: MachineRegime,
    stack: EntryStack,
    preemption: Preemption,
) -> StatePlan {
    StatePlan {
        initial_regime,
        interrupted_state: MachineStateSet::new([MachineState::GeneralRegisters]),
        saved_state: MachineStateSet::new([MachineState::VectorRegisters]),
        restored_state: MachineStateSet::new([MachineState::Flags]),
        permitted_transitive_use: MachineStateSet::new([MachineState::InstructionPointer]),
        stack,
        preemption,
    }
}

const PINNED_STATE_SETS: [u8; 8] = [0x01, 0, 0x02, 0, 0x04, 0, 0x08, 0];

#[test]
fn state_plan_identity_bytes_are_pinned_for_every_variant() {
    let regimes: [(MachineRegime, &[u8]); 2] = [
        (MachineRegime::X86Long64, &[1]),
        (MachineRegime::Aarch64A64 { exception_level: 2 }, &[2, 2]),
    ];
    let stacks: [(EntryStack, &[u8]); 3] = [
        (EntryStack::Interrupted, &[1]),
        (EntryStack::Dedicated { class: 0x0403 }, &[2, 0x03, 0x04]),
        (EntryStack::ProviderSelected, &[3]),
    ];
    let preemptions: [(Preemption, &[u8]); 4] = [
        (Preemption::NotApplicable, &[1]),
        (Preemption::Masked, &[2]),
        (
            Preemption::Nestable {
                maximum_depth: 0x0605,
            },
            &[3, 0x05, 0x06],
        ),
        (Preemption::ProviderDefined, &[4]),
    ];
    for (regime, regime_bytes) in regimes {
        for (stack, stack_bytes) in stacks {
            for (preemption, preemption_bytes) in preemptions {
                let mut expected = regime_bytes.to_vec();
                expected.extend_from_slice(&PINNED_STATE_SETS);
                expected.extend_from_slice(stack_bytes);
                expected.extend_from_slice(preemption_bytes);
                let mut bytes = Vec::new();
                encode_state_plan_identity(
                    &mut bytes,
                    &pinned_state_plan(regime, stack, preemption),
                );
                assert_eq!(bytes, expected, "{regime:?} {stack:?} {preemption:?}");
            }
        }
    }
}

#[test]
fn wasm_state_plan_identity_and_address_value_shapes() {
    let addr32 = ValueShape::for_closed_integer(
        semantic_vocabulary::ClosedIntegerType::address(32).unwrap(),
    )
    .expect("32-bit address ValueShape");
    assert_eq!((addr32.byte_size, addr32.alignment), (4, 4));
    let addr64 = ValueShape::for_closed_integer(
        semantic_vocabulary::ClosedIntegerType::address(64).unwrap(),
    )
    .expect("64-bit address ValueShape");
    assert_eq!((addr64.byte_size, addr64.alignment), (8, 8));

    for (regime, expected_tag) in [
        (MachineRegime::Wasm32Linear, 3u8),
        (MachineRegime::Wasm64Linear, 4u8),
    ] {
        let mut expected = vec![expected_tag];
        expected.extend_from_slice(&PINNED_STATE_SETS);
        expected.extend_from_slice(&[3, 1]);
        let mut bytes = Vec::new();
        encode_state_plan_identity(
            &mut bytes,
            &pinned_state_plan(
                regime,
                EntryStack::ProviderSelected,
                Preemption::NotApplicable,
            ),
        );
        assert_eq!(bytes, expected, "{regime:?}");
    }
}

#[test]
fn state_plan_opportunistic_vector_permission_matches_entry_contract() {
    let base = StatePlan {
        initial_regime: MachineRegime::X86Long64,
        interrupted_state: MachineStateSet::new([
            MachineState::GeneralRegisters,
            MachineState::Flags,
            MachineState::InstructionPointer,
            MachineState::StackPointer,
        ]),
        saved_state: MachineStateSet::new([
            MachineState::GeneralRegisters,
            MachineState::Flags,
            MachineState::InstructionPointer,
            MachineState::StackPointer,
        ]),
        restored_state: MachineStateSet::new([
            MachineState::GeneralRegisters,
            MachineState::Flags,
            MachineState::InstructionPointer,
            MachineState::StackPointer,
        ]),
        permitted_transitive_use: MachineStateSet::new([
            MachineState::GeneralRegisters,
            MachineState::Flags,
            MachineState::InstructionPointer,
            MachineState::StackPointer,
        ]),
        stack: EntryStack::Interrupted,
        preemption: Preemption::Masked,
    };
    let vector = MachineStateSet::new([MachineState::VectorRegisters]);

    // Vector registers neither permitted nor restored.
    assert!(!base.permits_opportunistic_vector_registers());

    // Vector registers interrupted and permitted, but not restored: still forbidden.
    let mut unsaved_interrupted = base.clone();
    unsaved_interrupted.interrupted_state = unsaved_interrupted.interrupted_state.union(vector);
    unsaved_interrupted.permitted_transitive_use =
        unsaved_interrupted.permitted_transitive_use.union(vector);
    assert!(!unsaved_interrupted.permits_opportunistic_vector_registers());

    // Vector registers interrupted, permitted, and restored: allowed.
    let mut restored_interrupted = unsaved_interrupted.clone();
    restored_interrupted.restored_state = restored_interrupted.restored_state.union(vector);
    assert!(restored_interrupted.permits_opportunistic_vector_registers());

    // Vector registers permitted and not part of interrupted state: allowed.
    let mut permitted_uninterrupted = base;
    permitted_uninterrupted.permitted_transitive_use = permitted_uninterrupted
        .permitted_transitive_use
        .union(vector);
    assert!(permitted_uninterrupted.permits_opportunistic_vector_registers());
}
