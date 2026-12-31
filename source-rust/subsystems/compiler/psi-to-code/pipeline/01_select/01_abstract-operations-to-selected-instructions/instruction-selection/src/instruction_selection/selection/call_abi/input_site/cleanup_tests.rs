// Unit tests verifying cleanup-action lookup, use-cut positions, and duplicate-owner rejection in `input_site`.

use super::*;
use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
use legalized_operations::{
    LegalizedScalarCall, LegalizedScalarReturn, LegalizedScalarReturnValue,
};
use semantic_vocabulary::{EdgeId, MachineId, ObligationId};
use target_vocabulary::{AbstractCallTarget, CallSiteOwner, NativeCallOrigin};

#[test]
fn cleanup_lookup_keeps_action_requirements_and_rejects_duplicate_owners() {
    let call_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let call = |requirement| LegalizedScalarCall {
        suspension_crossing: None,
        source: NativeCallOrigin::Authored,
        target: AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
        call_plan: call_plan.clone(),
        arguments: std::sync::Arc::from([]),
        result_placement: None,
        structural_result: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: vec![ObligationId::new(requirement).unwrap()].into(),
        crash_continuations: std::sync::Arc::from([]),
    };
    let mut function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: call_plan.clone(),
        parameters: Vec::new(),
        structural: None,
        entry_block: BlockId::new(1).unwrap(),
        blocks: [1, 2]
            .map(|index| {
                let edge = EdgeId::new(index).unwrap();
                crate::test_support::fixtures::BlockFixture {
                    id: BlockId::new(index).unwrap(),
                    parameters: Vec::new(),
                    structural_parameters: std::sync::Arc::from([]),
                    instructions: Vec::new(),
                    terminator: LegalizedScalarTerminator::ReturnCleanup {
                        returned: LegalizedScalarReturn {
                            edge,
                            value: LegalizedScalarReturnValue::Unit,
                            work: Vec::new().into(),
                            effect: operation_evidence::provenance::EffectLink {
                                input: 0,
                                output: 1,
                            },
                            ownership: Vec::new().into(),
                        },
                        calls: vec![
                            (
                                CallSiteOwner::CleanupAction {
                                    edge,
                                    action_ordinal: 0,
                                },
                                call(index * 2),
                            ),
                            (
                                CallSiteOwner::CleanupAction {
                                    edge,
                                    action_ordinal: 1,
                                },
                                call(index * 2 + 1),
                            ),
                        ]
                        .into(),
                    },
                }
            })
            .into_iter()
            .collect(),
    };
    let geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &[],
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    {
        let fixture = crate::test_support::fixture_slab(function.clone());
        let source =
            crate::instruction_selection::native_geometry::NativeFunction::new(&fixture, &geometry);
        for index in [1, 2] {
            for action_ordinal in [0, 1] {
                let site = InvocationSite::Cleanup {
                    edge: EdgeId::new(index).unwrap(),
                    action_ordinal,
                };
                let actual = cleanup_call(&source, site).unwrap();
                assert_eq!(
                    actual.requirement_obligations,
                    [ObligationId::new(index * 2 + u64::from(action_ordinal)).unwrap()].into()
                );
                assert_eq!(
                    use_cut(&source, site),
                    Some((BlockId::new(index).unwrap(), 0))
                );
                let mut changed = actual.clone();
                let mut obligations = changed.requirement_obligations.to_vec();
                obligations[0] = ObligationId::new(99).unwrap();
                changed.requirement_obligations = obligations.into();
                assert_ne!(cleanup_call(&source, site), Some(&changed));
            }
        }
        assert!(
            cleanup_call(
                &source,
                InvocationSite::Cleanup {
                    edge: EdgeId::new(1).unwrap(),
                    action_ordinal: 2
                }
            )
            .is_none()
        );
        assert!(
            use_cut(
                &source,
                InvocationSite::Operation(OperationId::new(1).unwrap())
            )
            .is_none()
        );
        assert!(
            use_cut(
                &source,
                InvocationSite::InvokeNoNormal(EdgeId::new(1).unwrap())
            )
            .is_none()
        );
    }
    let LegalizedScalarTerminator::ReturnCleanup { calls, .. } = &mut function.blocks[0].terminator
    else {
        unreachable!()
    };
    *calls = std::sync::Arc::from([calls[0].clone(), calls[0].clone()]);
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source =
        crate::instruction_selection::native_geometry::NativeFunction::new(&fixture, &geometry);
    assert!(
        cleanup_call(
            &source,
            InvocationSite::Cleanup {
                edge: EdgeId::new(1).unwrap(),
                action_ordinal: 0
            }
        )
        .is_none()
    );
}
