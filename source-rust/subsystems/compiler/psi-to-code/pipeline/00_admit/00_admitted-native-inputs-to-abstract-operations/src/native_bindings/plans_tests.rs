// Unit tests for `native_bindings::plans` covering target-locator rejection,
// authored-target retention, and requirement/service contract matching.

use super::*;
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity, TerminalStorageScheduleIdentity,
};
use build_model::receipts::{NativeBindingMaterialization, NativeBuildEvaluation};
use semantic_vocabulary::WorkScheduleIdentity;
use semantic_vocabulary::source_selections::ProductTarget;
use std::sync::Arc;

const REQUIREMENT: &str = "Clock::now";

fn supply(target: ProductTarget, locator: NativeBindingLocator) -> NativeBindingMaterialization {
    let measurement = EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
    };
    let limits = BuildEvaluationSponsorLimits::new(100, 100, 8, 8, 100, 100, 100, 100).unwrap();
    let sponsor = BuildEvaluationSponsor::new_with_measurement(limits, measurement).unwrap();
    let usage = *sponsor
        .begin_invocation(measurement, 100)
        .unwrap()
        .snapshot()
        .unwrap()
        .record();
    NativeBindingMaterialization {
        requirement_identity: REQUIREMENT.into(),
        service_declaration: [1; 32],
        target: Box::from(target.canonical_name()),
        locator,
        producer_identity: "build::bind_clock".into(),
        supplier_package: semantic_vocabulary::PackageKeyIdentity::from_digest([3; 32]).unwrap(),
        source_occurrence_digest: [5; 32],
        evaluation: Arc::new(NativeBuildEvaluation {
            dependency_preparations: Arc::default(),
            terminal_code: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
            },
            usage,
            observation_digest: [9; 32],
        }),
    }
}

#[test]
fn a_target_that_is_not_selected_still_refuses_its_invalid_locator() {
    let refused = normalize_native_binding(
        &supply(
            ProductTarget::WindowsX86_64,
            NativeBindingLocator::Syscall { number: 60 },
        ),
        REQUIREMENT,
        &[1; 32],
        &mut Default::default(),
    )
    .expect_err("every authored target's locator is checked under that target");
    assert!(
        refused.contains("not applicable to its target"),
        "{refused:?}"
    );
}

#[test]
fn a_native_locator_receipt_retains_its_authored_target() {
    let binding = normalize_native_binding(
        &supply(
            ProductTarget::LinuxArm64,
            NativeBindingLocator::Syscall { number: 60 },
        ),
        REQUIREMENT,
        &[1; 32],
        &mut Default::default(),
    )
    .expect("an authored target's valid locator retains its evaluation receipt");
    let build_providers::plans::EvaluatedNativeBinding::Syscall(binding) = binding else {
        panic!("the syscall locator must retain its mechanism");
    };
    assert_eq!(binding.target(), target::TargetProfile::LinuxArm64);
}

#[test]
fn a_completed_build_binding_requires_its_own_callable_and_service_contract() {
    let binding = supply(
        ProductTarget::LinuxArm64,
        NativeBindingLocator::Syscall { number: 60 },
    );
    for (callable, service, refusal) in [
        (
            "Clock::later",
            [1; 32],
            "completed Build binding belongs to a different requirement",
        ),
        (
            REQUIREMENT,
            [2; 32],
            "completed Build binding belongs to a different service contract",
        ),
    ] {
        assert_eq!(
            normalize_native_binding(&binding, callable, &service, &mut Default::default())
                .unwrap_err(),
            refusal,
        );
    }
}
