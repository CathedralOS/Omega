// Unit tests for float call-result register widths and large claim-source uniqueness checks.

use super::{LegalizedScalarCall, LegalizedScalarCallShapeError, ValueLocation, ValueShape};

#[test]
fn scalar_float_call_result_retains_exact_direct_width() {
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::windows_x64(),
        target::NativeTarget::macos_arm64(),
    ] {
        for width in [4, 8] {
            let call_plan = calling_conventions::evaluate_call_plan(
                calling_conventions::CallingPolicy::native_for_target(target),
                &calling_conventions::CallSignature {
                    parameters: Vec::new(),
                    result: Some(ValueShape::float(width as u16)),
                },
            )
            .unwrap();
            let mut call = LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: std::sync::Arc::from([]),
                access_bindings: std::sync::Arc::from([]),
                structural_result: None,
                source: crate::NativeCallOrigin::Authored,
                claim_transfers: std::sync::Arc::from([]),
                target: crate::AbstractCallTarget::Machine(
                    semantic_vocabulary::MachineId::new(1).unwrap(),
                ),
                arguments: std::sync::Arc::from([]),
                result_placement: call_plan.result.clone(),
                call_plan,
                requirement_obligations: std::sync::Arc::from([]),
                crash_continuations: std::sync::Arc::from([]),
            };
            call.validate_shape().unwrap();
            let result = call.result_placement.as_mut().unwrap();
            let ValueLocation::Register { byte_size, .. } = &mut result.locations[0] else {
                panic!("direct scalar float result");
            };
            *byte_size = if width == 4 { 8 } else { 4 };
            call.call_plan.result = call.result_placement.clone();
            assert_eq!(
                call.validate_shape(),
                Err(LegalizedScalarCallShapeError::Result)
            );
        }
    }
}

#[test]
fn source_claims_unique_handles_large_sets_with_and_without_duplicates() {
    use operation_evidence::completion_claims::CompletionClaimSource;
    use semantic_vocabulary::ClaimId;

    let make = |raw| CompletionClaimSource {
        claim: ClaimId::new(raw).unwrap(),
        entry: None,
        content: None,
    };
    let unique: Vec<_> = (1..=12).map(make).collect();
    assert!(super::source_claims_unique(&unique));

    let mut duplicate = unique.clone();
    duplicate[9] = make(3);
    assert!(!super::source_claims_unique(&duplicate));
}
